# Incolith 言語設計仕様書 (Language Design Document)

## 1. 概要 (Overview)

| 項目               | 内容                                                                                     |
| :----------------- | :--------------------------------------------------------------------------------------- |
| **言語名**         | Incolith (インコリス)                                                                      |
| **リポジトリ名**   | `incolith-lang`                                                                            |
| **主要ターゲット** | システムズプログラミング、CLIツール、ゲームエンジン・組み込み、高スループットサーバー    |
| **コンパイラ方式** | AOTコンパイラ (LLVM IR 直接生成によるネイティブバイナリ出力)                             |
| **型システム**     | ハイブリッド方式 (公称型 class/struct + 構造的 interface) ＋ 静的型推論                  |
| **メモリ管理**     | Nim風 ORC (スレッド局所・非アトミック高速ARC + 循環参照コレクタ, STW GC無し)             |
| **構文スタイル**   | TypeScript 風の親しみやすく表現力の高い構文 (`async`/`await` 統合)                       |
| **主な特徴**       | スクリプト感覚で書ける低レベルプログラミング (生ポインタ、C-FFI、決定論的解放、並列処理) |

---

## 2. 設計思想 & コンセプト (Core Philosophy)

1. **TypeScriptの書き味 × C/Rustの実行性能**:
   - Web開発者にも馴染み深い `let` / `const` / `class` / アロー関数 / インターフェース構文を採用。
   - 実行時はLLVMによる高度な最適化を受け、C/C++に匹敵するネイティブコードとして動作。
2. **Stop-The-World (STW) GC の排除**:
   - 大規模なガベージコレクションによる一時停止を排除し、予測可能なレイテンシと決定論的なメモリ解放を実現。
   - Nimの ORC アプローチ（ムーブセマンティクス＋ARC＋循環参照コレクタ）を採用。
3. **日常の `class` と低レベルの `struct` (C#/Swift 思想)**:
   - 日常のオブジェクト指向・ビジネスロジックは TypeScript 風の `class`（ORC管理参照型）で記述。
   - メモリ配置が厳密なバッファやC言語連携、ゼロコストなデータ構造には `struct`（スタック値型）を使用。
4. **純粋なクラスベース オブジェクト指向 (プロトタイプベースの完全排除)**:
   - TypeScript/ES6の `class` 構文のみを採用し、JavaScript伝統のプロトタイプチェーン (`prototype`, `__proto__`) やコンストラクタ関数によるインスタンス化を完全に排除。
   - AOTコンパイラに最適化された静的なメモリレイアウトと仮想関数テーブル (vtable) により、オーバーヘッドのない高速なフィールドアクセスとメソッド呼び出しを実現。
5. **ES Modules スタイルのモジュール設計 (`namespace` の排除)**:
   - TypeScriptのレガシーな `namespace`（内部モジュール）は非対応。
   - 1ファイル＝1モジュールを基本とし、標準的な `import` / `export` 構文でファイル間連携を行う。
   - 依存関係が静的に解決されるため、シンボルの名前衝突を防ぎ、コンパイル時のデッドコード除去（Tree Shaking）が容易。
6. **明示的でゼロコストなエラーハンドリング (`Result<T, E>` + `try` 式)**:
   - C++風の例外巻き戻し（Stack Unwind）を排除し、型安全な判別共用体 `Result<T, E>`（`Ok` / `Err`）による戻り値ベースのエラー処理を採用。
   - エラー伝播には新記号を増やさず、既存キーワード `try` 式（`let val = try expr;`）を使用。`?`（オプショナル型やチェーン）との記号衝突を防ぐ。
7. **`switch` の近代化とパターンマッチング (`when` ガード)**:
   - 新キーワード `match` は導入せず、馴染み深い `switch` / `case` をパターンマッチング可能に拡張。
   - C言語由来の暗黙のフォールスルーを廃止し、自動 break とする。
   - 文（Statement）と式（Expression）の両方に対応し、ガード節には C# や TC39 提案と親和性の高い `when` キーワードを採用。
8. **第一級の非同期・並行処理 (`async`/`await` + `spawn` + `Channel`)**:
   - 高スループットな非同期I/O処理のために、TypeScript風のスタックレスコルーチン `async` / `await` を最初から標準装備。
   - マルチコア並列計算には、スレッドプールへタスクを投入して `Promise<T>` を返す `spawn()` を採用。
   - スレッド間の安全な協調には、データ競合（Data Race）を根本から排除する所有権ムーブ方式の `Channel<T>` を提供。

---

## 3. 型システム (Type System)

### 3.1 ハイブリッド型付け (Hybrid Typing)

* **クラス (`class`) — 公称型 (Nominal Typing) & 参照型 (Heap / ORC)**:
  - ES6/TypeScript と同様に `class` 構文で定義し、`new` で生成、参照として受け渡す。
  - **プロトタイプベースの完全排除**: JavaScriptのプロトタイプ継承や実行時の動的プロパティ追加・モンキーパッチは採用せず、静的なクラス継承 (`extends`) および vtable ディスパッチを採用。
  - **アクセス修飾子 (TypeScript準拠)**:
    - **なし (デフォルト)** / **`public`**: どこからでもアクセス可能。
    - **`protected`**: 定義クラス内およびサブクラス（派生クラス）からアクセス可能。
    - **`private`** / **`#識別子`**: 定義クラス内からのみアクセス可能。
  - **アクセサプロパティ (`get` / `set`)**:
    - クラスメンバとして TypeScript 風のゲッター／セッター（`get prop(): T { ... }` / `set prop(v: T) { ... }`、`#private` や `static`・アクセス修飾子と併用可）を定義可能。
    - `get` / `set` は予約語ではなく**文脈キーワード**であり、同一行で識別子または `#識別子` が続く場合のみアクセサとして解釈される（単体のフィールド名 `get` や通常メソッド名 `get()` としても利用可能）。
  - **コンストラクタ引数プロパティ (`class` / `struct` 共通)**:
    - `class` および `struct` はそれぞれ最大 1 つの `constructor` を持つことができ、TypeScript と同様に引数へ `public` / `protected` / `private` / `readonly` 修飾子を付与して同名フィールドの宣言と初期化を兼ねることができる（通常の関数・メソッドの仮引数への修飾子付与はコンパイルエラー）。
  - メモリはヒープに確保され、Nim風 ORC (ARC + Cycle Collector) により自動管理。
* **構造体 (`struct`) — 公称型 (Nominal Typing) & 値型 (Stack / C-ABI)**:
  - スタック上にインライン展開され、コピーまたはムーブセマンティクスで動作。
  - メモリレイアウトが静的に確定し、C言語の `struct` と1:1のバイナリ互換性を持つ。
  - **メソッド定義と静的直接呼び出し (Zero-cost Direct Call)**:
    - メソッド、コンストラクタ（`constructor`）、静的メソッドを定義可能。
    - vtable を介さずコンパイル時に直接呼び出し（Direct Call）へ解決され、インライン展開されるためオーバーヘッドは完全にゼロ。
  - **フィールド変更の静的検査 (キーワード不要)**:
    - メソッド内で自身のフィールドを変更する場合、コンパイラが静的に自動検知。
    - `const` で宣言されたインスタンスから変更メソッドを呼び出すとコンパイルエラー（`let` で宣言された可変インスタンスからのみ呼び出し可能）。
  - **継承の禁止 (C# 方式)**:
    - `struct` の継承（`extends`）は禁止（構文エラー）。メモリの断片化やスライシングを防ぎ、再利用には合成（Composition）、多態性には `interface` 適合（構造的型付けまたは明示的な `implements`）を用いる。
* **インターフェース (`interface`) — 構造的型付け (Structural Typing)**:
  - TypeScriptの Duck Typing と同様、要求する形状（プロパティ・メソッド）を満たしていれば、明示的な `implements` なしに `class` や `struct` を渡すことが可能（`public` かつ非静的メンバのみ適合対象、`readonly` プロパティには可変フィールド／getter のみアクセサのいずれも適合、可変プロパティには可変フィールド／getter+setter ペアが必須）。
  - **Object Safety (Rust 方式)**: `Self` 型を参照するメンバまたはジェネリックメソッドを含む `interface` はジェネリック型制約（`<T extends I>`）および `implements` 宣言専用とし、変数・引数・戻り値・配列要素等の動的型としての直接使用はコンパイルエラーとする。
  - **変性 (Variance)**: メソッドシグネチャ適合・関数型代入・`class` メソッドオーバーライドでは **引数反変・戻り値共変** の型安全変性を統一採用する。
  - **ディスパッチ方式とメモリモデル**:
    1. **静的単相化 (Monomorphization)**: ジェネリクス（`<T extends HasPosition>` 等）では具象型ごとに専用コードを直接インライン展開し、ボクシングなしの最高速（ゼロコスト）で実行。
    2. **動的ディスパッチ (Fat Pointer: データポインタ + vtable)**: インターフェース型の変数やコレクション要素として動的に受け渡す場合に使用。
    3. **値型の自動ボックス化 (Auto-Boxing / ORC管理)**: スタック上の値型（`struct` や匿名構造体）を動的インターフェース型に代入・変換する際、自動的にヒープへボックス化（ORC管理）される。これにより、インターフェースをクラスフィールドに保存したり関数から `return` した場合でも、スタック破棄によるダングリングポインタを原理的に防止。
       - *補足（ボックス化と変更操作）*: 動的インターフェース変数に対して状態変更メソッドを呼び出した場合、更新されるのはヒープ上のボックス化コピー側であり、元のスタック上の `struct` 変数は変更されない（C# の Boxing と同様の挙動）。元の `struct` をインプレースで書き換えたい場合は、ジェネリクスによる静的単相化と可変参照（例: `function update<T extends Movable>(target: &T)`）を使用する。

```typescript
// 1. 構造的型 (Structural): 形状に適合すればマッチ
interface HasPosition {
    x: double;
    y: double;
}

function printPosition(pos: HasPosition) {
    console.log(`Position: (${pos.x}, ${pos.y})`);
}

// 2. 構造体 (値型・スタック): HasPosition の形状を満たすため渡せる
struct Vector2 {
    x: double;
    y: double;
}
let v = Vector2 { x: 10.0, y: 20.0 };
printPosition(v);

// 3. クラス (参照型・ヒープ/ORC): こちらも HasPosition を満たせば渡せる
class Player {
    name: string;
    x: double;
    y: double;

    constructor(name: string, x: double, y: double) {
        this.name = name;
        this.x = x;
        this.y = y;
    }
}
let player = new Player("Hero", 0.0, 5.0);
printPosition(player);
```

### 3.2 統一型階層 (Unified Type Hierarchy - 単一の基底 Object)

C# (`System.Object`) や Ruby (`Object`) のように、すべての型が頂点にある単一の既定クラス **`Object`** (エイリアス: `object`) から派生する統一型システムを採用。

```mermaid
flowchart BT
    Primitive["プリミティブ型 (int, double 等)"] --> ValueType["ValueType (概念的派生 / 値型)"]
    Struct["struct 構造体"] --> ValueType
    Enum["enum 直和型 / 列挙型"] --> ValueType
    ValueType --> Obj["Object / object"]
    Class["class ユーザー定義クラス (参照型・ORC管理)"] --> Obj
```

* **全クラスの暗黙継承**:
  - すべての `class` は、基底クラスが明示されない限り暗黙的に `Object` を継承する。
  - すべての型で共通の標準メソッド（`.toString()`, `.equals()`, `.getHashCode()` など）が利用可能。
* **プリミティブ型・構造体の概念的継承と最適化**:
  - プリミティブ型や `struct` も概念上は `Object` の派生として扱われ、`42.toString()` のような直感的な記述が可能。
  - **生ポインタおよび借用ビューの分離 (C# 方式)**: 低レベル生ポインタ（`*T`, `*const T`, `rawptr`）および Second-class 借用型（`&T`, `&const T`, `Span<T>`, `ReadonlySpan<T>`）は `Object` 階層から分離し、`Object` への代入・自動ボックス化・`as` 変換（`Object` や動的 `interface` との間のキャスト）および `Object` メソッドフォールバックの対象外とする（ORC 管理クラスの生ポインタ化には `FFI.intoRaw` を使用）。
  - **実行時オーバーヘッドの排除 (Zero-cost Primitive Optimization)**:
    1. **非ボックス化 (Unboxed by default)**: 通常の計算・変数保持・引数渡しでは、ヒープ割り当てを行わず LLVM のネイティブスカラー（`i32`, `double` 等）としてレジスタ/スタック上で直接処理。
    2. **静的呼び出し解決 (Devirtualization)**: プリミティブに対する `.toString()` 等の呼び出しは、仮想関数テーブル (vtable) を経由せず、コンパイル時に専用の関数（例: `Int32_toString(val)`) へ直接解決・インライン化される。
    3. **必要時のみのボクシング (Boxing / Unboxing)**: 明示的に `let obj: Object = 100;` のように参照型の基底として扱われる場合のみ、ヒープ上に一時ボックス化（ORC管理）される。ジェネリクスでは静的単相化 (Monomorphization) を行うため、ボクシングなしで最高速動作する。
* **`is` 演算子による型検査とユーザー定義型ガード (`expr is Type` / `param is Type`)**:
  - **式としての型判定 (`expr is Type`)**: JavaScript/TypeScript の `typeof` と `instanceof` を単一の `is` 演算子に統一。クラス継承階層、インターフェース適合、および `Object` にボックス化されたプリミティブ・構造体の実行時型判定をサポートし、`if (x is TargetType)` の条件分岐内で自動的に `x` の型を `TargetType` へ絞り込む。
  - **型ガード述語 (`param is Type`)**: 関数やメソッドの戻り値型注釈として `param is Type`（実行時の実体は `bool`）を指定可能。呼び出し側の条件分岐において TypeScript 準拠のフロー型絞り込みを提供する。

### 3.3 プリミティブ型一覧
プリミティブ型は C# 風の型名と Rust 風のエイリアス () 内のどちらでも定義可能。
- **整数型**: `byte(i8)`, `short(i16)`, `int(i32)`, `long(i64)`, `isize` / `ubyte(u8)`, `ushort(u16)`, `uint(u32)`, `ulong(u64)`, `size_t(usize)`
- **浮動小数点数**: `float(f32)`, `double(f64)`
- **真偽値**: `bool` (`true`, `false`)
- **文字・文字列**: `char` (UTF-32/Unicode スカラー値: 4バイト), `string` (フレキシブル内部表現、ORC管理ヒープ文字列)
  - **フレキシブル文字列モデル (PEP 393 風)**:
    - 最大コードポイントに応じて、内部バッファを **1バイト幅 (ASCII/Latin-1)** / **2バイト幅 (UCS-2)** / **4バイト幅 (UCS-4/UTF-32)** のいずれかの固定長配列として保持。
    - **文字単位の $O(1)$ ランダムアクセス**: `str[i]` は文字幅に応じたオフセット（`i * width`）で即座にアクセスでき、戻り値は `char`。文字の途中で切れる不整合が原理的に発生しない。
    - **直感的な文字数管理**: `str.length`（`int` 型）は文字（コードポイント）数を常に $O(1)$ で取得可能。
  - **C-FFI / 外部連携**:
    - C言語（`const char*`）と連携する際は、明示的な変換メソッド（`str.toCString(): CString`、ポインタ取得は `cStr.asPtr(): *const ubyte`）を利用。
    - OS/ネットワーク I/O 向けの UTF-8 等バイト列変換は `string` のメソッドではなく、標準ライブラリの `TextEncoder` / `TextDecoder` 等の専用クラスで行う。
- **低レベルポインタ**: `*T` (可変生ポインタ), `*const T` (不変生ポインタ), `rawptr` (Cの `void*`)
- **参照**: `&T` (可変参照), `&const T` (不変参照)
  - **`mut` キーワードの排除と `const` による統一**: ポインタ・参照ともに `mut` キーワードは設けず、`const` の有無（可変: `*T` / `&T`、不変: `*const T` / `&const T`）で一貫して表現する。
  - **用途**: 主に値型（`struct`, `T[N]`）を関数引数として渡す際のコピー回避（ゼロコスト参照渡し）および呼び出し元変数のインプレース更新に使用。
  - **呼び出し側構文（`&val` への統一）と厳格なアドレス可能 LValue 規則**:
    - 参照渡し・アドレス取得の式は常に `&expr` と記述する。`expr` が `let`（可変）であれば `&T` / `*T` と `&const T` / `*const T` の両方に渡すことができ、`const`（不変）や読み取り専用ビューであれば不変の `&const T` / `*const T` にのみ渡せる（可変の `&T` / `*T` へ渡すとコンパイルエラー）。
    - **`&expr` で許可される LValue 対象**: アドレス可能なメモリ実体を持つ式（変数・仮引数・外部変数、実体フィールド、`T[]` / `readonly T[]` / `T[N]` / `Span<T>` / `ReadonlySpan<T>` / `*T` の連続要素添字 `arr[i]`、および `*ptr` の参照外し）に限定する。メモリ実体を指さない `get` / `set` アクセサプロパティ（`&obj.prop`）、ハッシュマップ検索（`&map[k]`）、`string` の文字添字（`&str[i]`）、および右辺値（リテラル・一時式）への `&` 適用はコンパイルエラーとする。
    - **要素型の不変性（Invariant）**: `&Derived` を `&Base` に渡すような型違いの参照束縛は禁止し、`&T` / `&const T`（および `*T` / `*const T`）の参照先要素型 `T` は不変一致とする（`&T` から `&const T` への縮退のみ可）。
  - **Second-class borrow 規則 (`&T`, `&const T`, `Span<T>`, `ReadonlySpan<T>`)**:
    - スタックと借用の安全性を保証するため、参照（`&T`, `&const T`）およびゼロコピー配列ビュー（`Span<T>`, `ReadonlySpan<T>`）はいずれも関数引数（関数型の仮引数含む）およびローカル変数の直接の型のみに限定する。ユーザー定義関数・メソッド・クロージャ・`interface`・関数型の戻り値、`struct` / `class` / `interface` のフィールド・プロパティ、`enum` ペイロード、一般ジェネリック型の型引数、トップレベル/`static` 変数、クロージャキャプチャ、およびタプル・固定長配列・匿名構造体・生ポインタ等への埋め込み（ローカル含む）はすべて禁止（`E3007`）とする。なお、配列・ビューの組み込みメソッド（`.asSpan()`, `.asReadonlySpan()`, `.sliceView()`）の戻り値のみレシーバ寿命に束縛された投影として許可する。
  - **局所排他制御（Swift 方式の静的エイリアシング規則 / `E3008`）**:
    - 同一の関数呼び出し内（メソッドレシーバ含む）において、同じルート変数（または重複するパス）に対する重複した借用のうち少なくとも 1 つが可変借用（`&T` または `Span<T>` / 変更メソッドレシーバ）である場合（例: `step(&pos, &pos)`, `mix(&arr[i], &arr[j])`, `proc(arr.asSpan(), arr.asReadonlySpan())`）はコンパイルエラー（`E3008`）とする。ただし `struct` の互いに直交する別フィールド（`&s.x, &s.y`）およびタプルの互いに異なる定数添字（`&t[0], &t[1]`）への借用は独立領域として許可する。
    - ローカルスコープで `&T` や `Span<T>` 等の借用が生存している期間（NLL 風の宣言から最終使用まで。ループ内で使用される場合はループ終端まで延長）は、可変借用（`&T` / `Span<T>`）の生存中は元のルート変数の読み取り・書き換え・再借用・背後 `T[]` のリサイズ/変更操作（`.push()`, `.pop()`, `.swap()` 等）を禁止し、不変借用（`&const T` / `ReadonlySpan<T>`）の生存中は書き換え・可変再借用・リサイズ操作を禁止する（読み取りと不変再借用は許可）。`.sliceView()` 等の派生ビューも元のルート変数を引き継いで追跡する。同一配列内の 2 要素交換や安全分割には `.swap(i, j)`（や将来の分割ビュー）を使用する。
- **空値**: `void`, `never`

### 3.4 列挙型・直和型とエラーハンドリング (Enums, Sum Types & Error Handling)

* **直和型としての `enum` (Swift / Rust スタイル)**:
  - 単純な数値列挙型だけでなく、ケースごとに関連データ（ペイロード）を持てる **代数的データ型（ADT / Tagged Union）** として定義。
  - **ゼロコスト値型 (Stack / Inline)**: スタック上に直接展開され、ヒープ割り当てはゼロ。内部メモリレイアウトは `[判別タグ (整数) + 最大ペイロード共用体]`。
  - **再帰的データ構造の扱い**: `enum Expr { Binary(Expr, Expr), ... }` のような直接の自己再帰は、型のサイズが無限大となりスタックサイズをコンパイル時に確定できないためコンパイルエラー。木構造やASTなどを表現する場合は、ヒープ確保される参照型（`class`、動的配列 `Expr[]`、またはヒープボックス型 `Box<T>`）を介してペイロードを保持する。
  - 単純な数値列挙（例: `enum HttpStatus { Ok = 200, ... }`）はデフォルトで `int`（32bit）基底として C-ABI と 1:1 で完全互換（`enum Flags : uint` のように基底整数型の明示指定も可能）。なお、同一 `enum` 内でペイロード付きバリアントと明示判別値（`= expr`）を混在させることはできない。
* **統一された標準 `enum` (`Option<T>` & `Result<T, E>`)**:
  - `Option<T>` や `Result<T, E>` は言語コアの特別扱いではなく、標準ライブラリの `enum`（直和型）として定義される：
    ```typescript
    enum Option<T> {
        None,
        Some(T),
    }

    enum Result<T, E> {
        Ok(T),
        Err(E),
    }
    ```
  - `T?` は `Option<T>` の糖衣構文。
  - **限定的な暗黙リフト (Rust 準拠)**: 通常の変数初期化・代入・`return` 等では `T` から `T?` への暗黙ラップは行わず、`Some(v)` / `null` / `None` を明示する（省略可能仮引数 `x?: T` の呼び出し実引数に限り `T` の直接渡しを許可）。
  - **オプショナル演算子 (`?.` / `??` / `!`)**:
    - **オプショナルチェーン (`?.`)**: TypeScript / Swift 準拠で `a?.b.c` / `a?.m()` / `a?.arr[i]` の括弧で区切られない後置チェーン全体へショートサーキット伝播し、結果型が `Option<Option<T>>` となる場合は `Option<T>` へフラット化する（括弧 `(a?.b).unwrapOr(def)` はチェーン境界を切る）。非 `Option` への `?.` 適用およびオプショナルチェーン結果への代入・アドレス取得（`a?.b = v`, `&a?.b`）はコンパイルエラーとする。
    - **Null 合体演算子 (`??`)**: 左辺は `Option<T>` 必須。右辺が `Option<T>` の場合は `Option<T>`（連鎖 `a ?? b ?? def` 対応）、右辺が `never`（`panic(...)` 等）または通常値 `T` の場合は `T` を返す。
    - **非 Null アサーション (`!`)**: `Option<T>` 必須で `T` を返す。
  - `Result<T, E>` はスタック/レジスタ上でゼロコストに受け渡し可能。

### 3.5 ジェネリクスと型制約 (Generics & Type Constraints)

* **TS ライクな型パラメータ構文**: `class Stack<T>`, `struct Pair<T, U>`, `function map<T, U>(...)`。
* **型制約 (`extends`)**: `T extends Comparable` や `<T extends HasPosition>` のように、`interface` や基底型による制約を指定。
* **型引数の不変性 (Invariant) とジェネリック `enum` 推論**:
  - すべての名目ジェネリックコンテナ／ビュー型（`Array<T>`, `ReadonlyArray<T>` (`readonly T[]`), `Map<K, V>`, `ReadonlyMap<K, V>`, `Span<T>`, `ReadonlySpan<T>`, `Box<T>` 等）の型パラメータは、ミュータブルコンテナの型安全性および非ボックス化値型（`int`, `struct` 等）の連続メモリレイアウト整合性を保つため、**読み取り専用ビューを含めすべて不変（Invariant）** とする（例: `Dog[]` から `readonly Animal[]` への共変代入は禁止）。
  - 関数・メソッド・`struct` リテラル・`new Class` に加え、ジェネリック `enum` バリアント（`Some`/`None`/`Ok`/`Err` およびユーザー定義ジェネリック `enum`）も引数および文脈型から型引数を自動推論する。
* **ジェネリック型エイリアスと透過展開 (`type`)**:
  - `type Pair<T> = [T, T]` のようなジェネリック型エイリアスも定義可能。型エイリアスは元の型に対する**透過的な別名**として展開されるため、型エイリアス自身を経由する自己循環・相互循環（`type Tree = Tree[]` のような間接参照を介した再帰を含む）はコンパイルエラーとする。再帰的な型定義には名目型（`class` / `struct` / `interface` / `enum`）を使用する。
* **静的単相化 (Monomorphization)**:
  - C++ のテンプレートや Rust のジェネリクスと同様、コンパイル時に具象型（`Stack<int>`, `Stack<string>` 等）ごとに専用の機械語コードを個別生成。
  - **ゼロコスト抽象化**: ボクシング/アンボクシングや実行時型情報チェックのオーバーヘッドが無く、手書きで最適化したコードと同等の最高速動作を実現。

### 3.6 配列・読み取り専用ビュー・スライスのメモリモデル (Arrays, Readonly Views & Spans)

* **可変長動的配列 (`T[]` または `Array<T>`)**:
  - 型を明示しないリテラル `let arr = [1, 2, 3, 4, 5];` は、可変長配列（デフォルトは `double[]`、後続で整数配列として使われる場合は逆推論により `int[]`）として推論。
  - **メモリモデル**: 参照型・ヒープ確保（Nim風 ORC管理）。要素数 `length` と容量 `capacity` を動的に管理。
  - `.push(elem)`, `.pop()`, `.swap(i, j)`, `.asSpan()`, `.asReadonlySpan()`, `.length`（`int` 型）などの操作をサポート。
* **読み取り専用配列ビュー (`readonly T[]` または `ReadonlyArray<T>`)**:
  - TypeScript 準拠の不変ビュー型。実行時のヒープ表現は `Array<T>` と同一であり、**`T[]` から `readonly T[]` への暗黙アップキャスト**をゼロコストで許可する（逆変換は不可）。型パラメータは `Array<T>` と同様に不変（Invariant）。
  - **操作制限**: 要素への代入（`arr[i] = v`）、`.push()`、`.pop()`、`.swap()`、可変 `&arr[i]` 取得、および `.asSpan()` の呼び出しはコンパイルエラーとする。`.length`、要素読み取り、`for..of`、`.slice()`、`.asReadonlySpan()`、および `&const arr[i]` の取得を許可する。
  - **型構文の優先順位**: 型位置の `readonly` は `*` / `&` と同じ前置型演算子（`prefixType`）として解釈し、動的配列型 `readonly T[]` のみを対象とする（プリミティブや値型への `readonly int`、`readonly int[5]`、あるいは修飾子なしの `readonly int[]?` などはコンパイルエラー）。そのため `readonly int?[]` は `ReadonlyArray<Option<int>>` となり、オプショナルな読み取り専用配列は `(readonly int[])?` または `ReadonlyArray<int>?` と記述する。
* **固定長配列 (`T[N]`)**:
  - 型注釈で要素数を明示した `let arr: int[5] = [1, 2, 3, 4, 5];` は固定長配列として扱われる。
  - **メモリモデル**: スタック上の**値型（ヒープ確保ゼロ）**。構造体（`struct`）メンバに含めた場合もインライン展開され、C言語の配列と1:1のバイナリ互換性を持つ。
  - サイズ `N` はコンパイル時定数整数で **`N >= 1`** が必須（`T[0]` や負サイズ・非定数式はコンパイルエラー）。リサイズ不可。
  - **静的長スプレッド**: `T[N]` リテラル内でのスプレッド `...src` は、静的長がコンパイル時に確定する `T[M]` およびタプル型のみ許可し、展開後の総要素数が `N` と一致することを検証する（動的配列 `T[]` / `readonly T[]` / `Span<T>` / `ReadonlySpan<T>` のスプレッドはコンパイルエラー）。
  - **引数受け渡し規則 (値コピー & 参照渡し)**: 関数引数に `arr: T[N]` をそのまま指定した場合は、C言語のようなポインタ退化（Array-to-Pointer Decay）は起こらず、`struct` と同様に**配列全体が値コピー（By-value Copy）**される。コピーのオーバーヘッドを避ける場合や呼び出し元配列を直接更新したい場合は、[3.3] で定義した参照（不変参照 `&const T[N]` または可変参照 `&T[N]`）または `.asSpan()` / `.asReadonlySpan()` を明示的に使用する。なお、`const` 宣言された `T[N]`（および `&const T[N]` / `readonly` フィールド経由）に対する `.asSpan()` はコンパイルエラー（`.asReadonlySpan()` のみ可）。
* **タプル型 (`[T, U, ...]`)**:
  - **文脈的リテラル構築**: 配列リテラル `[e1, e2, ...]` は期待型がタプル型 `[T, U, ...]` の場合にタプルとして解釈・型検査される（期待型がない異種要素リテラル `[1, "a"]` は引き続き配列の型不一致エラーとなる）。スプレッド `...src` は `T[N]` と同様に静的長が確定するタプルおよび `T[M]` のみを展開対象とする。
  - **添字アクセスと可変性**: `t[i]` の添字 `i` はコンパイル時定数の非負整数かつ範囲内（`0 <= i < len`）のみ許可する。可変性・アドレス取得規則は `struct` / `T[N]` と同一であり、`let` 変数上のタプルは `t[0] = v` および `&t[0]` が可能で、`const` 変数および `&const` 参照上では読み取りと `&const t[0]` のみを許可する。
* **所有スライス (`.slice()` メソッド — コピー生成)**:
  - **JavaScript 同様のシャローコピー**: 配列（`T[]`, `readonly T[]`）、固定長配列（`T[N]`）、およびビュー（`Span<T>`, `ReadonlySpan<T>`）に対する `.slice(start, end?)` は、切り出した要素を持つ新しい動的配列（`T[]`、ヒープ/ORC管理）を生成して返却。
  - **安全性と直感性**: ライフタイムやダングリングポインタ（Use-After-Free）の懸念が原理的に存在せず、関数から自由に `return` 可能。文字列の `string.substring()` とも一貫した仕様（新しいコピーを生成）。
* **ゼロコピー連続メモリビュー (`Span<T>` / `ReadonlySpan<T>` — Second-class 借用)**:
  - ヒープ割り当てを一切行わずに配列や固定長配列の連続領域（または部分区間）を安全に走査・更新するための組み込み **Second-class 値型**（内部表現は `[先頭ポインタ + 要素数 length]` の 2 ワード、境界チェック付き、`Object` 階層外）。
  - **明示的生成**: `T[]` / `T[N]`（可変時）からは `.asSpan()`（`Span<T>`）または `.asReadonlySpan()`（`ReadonlySpan<T>`）を、`readonly T[]` / `const T[N]` からは `.asReadonlySpan()` を明示的に呼び出して生成する。`Span<T>` から `ReadonlySpan<T>` への暗黙縮退は許可する。
  - **部分ビューと操作**: `.sliceView(start, end?)` によりゼロコピーのまま部分範囲の `Span<T>` / `ReadonlySpan<T>` を切り出せる。`Span<T>` は要素の読み書き・`&span[i]`・`.swap(i, j)` を許可し、`ReadonlySpan<T>` は読み取りと `&const span[i]` のみを許可する。
  - さらなる低レベル制御（手動アロケータや C バッファのゼロコピー参照）が必要な場合は、`unsafe` ブロックと生ポインタ `*T` / `*const T` + 長さを使用する。

### 3.7 オブジェクトリテラルとディクショナリ型 (Object Literals & Dictionaries)

TypeScript ライクなオブジェクト記法を、キーの記述形式によって「静的・ゼロコストな匿名構造体」と「動的・柔軟なディクショナリ型」の2系統に明確に分離して解釈。

1. **識別子キー `{ key: value }` — 匿名構造体 (値型・スタック確保)**:
   - **固定形状・厳格値型**: 実行時のプロパティの動的な追加・削除、幅部分型（余剰フィールド許容）、および公称 `struct` への暗黙代入は禁止し、匿名構造体同士はメンバ完全一致のみ代入可とする（ただし同一メンバ構成での非 `readonly` フィールドから `readonly` フィールド方向への代入は許可。多態性には `interface` を使用）。
   - **既存フィールドの可変性**: `struct` と同様に値型として扱い、`let` 変数上の匿名構造体は既存フィールドへの代入（`p.x = 30`）および可変参照（`&p.x`）を許可し、`const` 変数・`readonly` フィールド・メソッドメンバへの代入および可変参照は禁止する。
   - **スプレッド構文 (`...`) とキー重複規則**: `{ ...base, z: 3 }` のように、既存の匿名構造体（またはその参照）を展開して新しい型・値を合成可能。スプレッド由来のキー重複は型変更を含めて後方優先で上書きされる一方、同一リテラル内の直接キー重複（例: `{ x: 1, x: 2 }`）はコンパイルエラーとする。
   - **関数・メソッドの保持**: メソッド構文や関数プロパティを値として保持可能（プロトタイプを持たないため、動的書き換えは不可。直接関数呼び出しとして最適化）。メソッド本体内では `this` により同一リテラルの匿名構造体フィールドを参照可能とする。
   - **構造的型付け (`interface`) への適合**: クラスを明示的に定義せず、`interface` を満たす即席オブジェクトとして渡すことが可能。
2. **文字列キー / 数値キー / 計算キー — ディクショナリ型 (参照型・ヒープ/ORC管理)**:
   - **動的なキー管理**: JavaScript に近い動的なハッシュマップ（`Map<K, V>`、文字列キーなら `Map<string, V>`）として動作。数値キーや非 `string` 計算キーの場合はキー型 `K` も統一推論する（異種キー混在はコンパイルエラー）。
   - **型統一・スプレッド・計算キー規則**:
     - **異種値型の暗黙 `Object` 化禁止**: 配列リテラルと同様に、型注釈のない `{ "a": 1, "b": "x" }` のような異種値型の混在はコンパイルエラー（`Map<string, Object>` の型注釈がある場合のみ自動ボックス化を許可）。
     - **キー形式の混在禁止**: 識別子キーと文字列キーを同一リテラル内に混在させる記述（例: `{ x: 1, "y": 2 }`）はコンパイルエラー。
     - **空リテラル `{}` の解釈**: 期待される型（文脈）が `Map<K, V>` または `ReadonlyMap<K, V>` の場合は空ディクショナリ、それ以外は空の匿名構造体（値型）として解釈。
     - **計算キー (`[expr]: value`) およびスプレッド (`...`)**: 計算キーは静的レイアウトを確定できないためディクショナリリテラル専用とし（`expr` は統一されたキー型）、`{ ...dictA, "k": "v" }` によるディクショナリ（`Map<K, V>` / `ReadonlyMap<K, V>`）同士のスプレッド合成（キー重複時は後方優先）もサポート。
   - **アクセス構文と名前衝突の解決**:
     - ブラケット記法（`map[key]`）および `Map<string, V>` 専用のドット記法（`map.key`）をサポート。
     - **名前衝突ルール**: ドット記法ではディクショナリ自身の組み込みメンバ（`.size`（`int` 型）, `.keys()`, `.clear()`, `.toString()` 等）が最優先される。組み込みと同名のキーへアクセスしたい場合はブラケット記法（`map["size"]`）を使用する。
   - **戻り値型・代入規則と Null 安全性**:
     - キーの参照結果（`map.key` / `map[key]`）は、未存在の可能性を表現する **`V?`（`Option<V>`）** を返す。
     - 存在しない場合は `None`（`null`）となり、Null合体演算子（`map.host ?? "localhost"`）やオプショナルチェーン（`map.host?.toUpperCase()`）、非Nullアサーション（`map.host!`）を用いて安全かつ簡潔に処理可能。
     - 単純代入（`map.key = v` / `map[key] = v`）は値型 `V` を期待し式全体の評価値も `V` とする一方、読み取り結果が `V?` となるため複合代入（`+=` 等）およびインクリメント／デクリメント（`++`/`--`）はコンパイルエラーとする。
   - **プロパティの削除**: `delete map.key`（`Map<string, V>` の非組み込みキー専用）または `delete map[key]`（および `.delete(key)` メソッド）による削除をサポートし、`delete` 式の戻り値型は **`bool`** とする（`delete map.size` のような組み込みメンバ指定はコンパイルエラーとし `delete map["size"]` を誘導する）。
   - **読み取り専用ディクショナリビュー (`ReadonlyMap<K, V>`)**:
     - `Map<K, V>` と同一のランタイム表現を持ち、**`Map<K, V>` から `ReadonlyMap<K, V>` への暗黙アップキャスト**をゼロコストで許可する（型パラメータ `K`, `V` は不変）。
     - 要素の追加・更新、`delete` 演算子、`.clear()`、`.delete()` はコンパイルエラーとし、`.size`、キー参照（`V?`、`ReadonlyMap<string, V>` のドット記法含む）、`.keys()`、`for..of`、`for..in` のみを許可する。
3. **コレクション反復 (`for..of` / `for..in`)**:
   - `for (let x of target)` は `T[]` / `readonly T[]` / `T[N]` / `Span<T>` / `ReadonlySpan<T>`（要素型 `T`）、`string`（`char`）、`Map<K, V>` / `ReadonlyMap<K, V>`（`[K, V]` タプル）に対応する。
   - `for (let k in target)` は `Map<K, V>` / `ReadonlyMap<K, V>` 専用（キー型 `K`）とし、配列や文字列への `for..in` はコンパイルエラーとする。

---

## 4. メモリ管理 (Memory Management - Nim風 ORC)

### 4.1 基本メカニズム
1. **値型 (`struct`) + デストラクタ (RAII)**:
   - スタック上の値や構造体はスコープを抜けた際に自動的にデストラクタ (`=destroy`) が呼ばれ、即時解放される。
2. **参照型 (`class`) + ORC (Owned Reference Counting)**:
   - `class` インスタンスはヒープに確保され、自動参照カウント (ARC) で管理される。
   - 所有権の移動時はムーブセマンティクスによりカウント操作をスキップしオーバーヘッドを抑制。
3. **循環参照コレクタ (Cycle Collector)**:
   - オブジェクトグラフ内の循環参照（A -> B -> A）を検出し、リークを防ぐ。
   - グローバルな一時停止 (Stop-The-World) を起こさず、確定的なタイミングで回収。
4. **決定論的リソース解放 (Deterministic Resource Management)**:
   - **RAII**: スタック上の `struct` や値型はスコープ脱出時に自動的にデストラクタが呼ばれ即時解放。
   - **`defer` 文**: C-FFI のメモリ解放やロック解除など、スコープ脱出時に必ず実行される後処理を登録。`defer` 内部での `return` / `try` / `await`、および `defer` 外への `break` / `continue` 脱出はコンパイルエラーとする（`defer` 内部完結ループの `break` / `continue` は許可）。
   - **`using` 宣言**: `Disposable` インターフェース（`.dispose(): void`）を構造的に満たす `class` / `struct` / 匿名構造体の自動破棄（TypeScript 5.2 準拠）。変数自体は再代入不可だが、`struct` のスコープ終了時の暗黙 `.dispose()` 呼び出しは変更メソッドであっても許可する。

### 4.2 低レベル制御とアロケータ
- **手動メモリ管理**: `alloc<T>()`, `dealloc(ptr)` を通じたヒープ確保。
- **アリーナアロケータ**: ゲームループやフレーム単位の処理向けにスコープ付きアロケータをサポート。

### 4.3 スレッドモデルと並行メモリ管理 (Threading & Concurrency)
1. **スレッド局所ヒープ (Thread-local Heap)**:
   - 各スレッドは独立したヒープを保持。通常の `class` の ORC 参照カウント操作は **非アトミック命令（最高速・オーバーヘッドゼロ）** で動作し、C言語並みのスループットを実現。
2. **所有権ムーブによるスレッド間通信 (Move Semantics)**:
   - `Channel<T>` や `spawn()` を介してスレッド間でヒープオブジェクトを受け渡す際、送信側スレッドから受信側スレッドへ **所有権のムーブ（移動）** が行われる。
   - スレッド境界を越えられる型 `T` は、現行の静的 Sendable 検査段階（診断コード `E3009`）では「プリミティブ型（`void`/`never`/`rawptr` を除く）」「不変型 `string`」「`Channel<Sendable>`」「全メンバが Sendable な値型（`struct` / `enum` / タプル / `T[N]` / 匿名構造体 / `Option` / `Result`）」に限定する。非アトミック ORC 参照型（`class` / `Array` / `ReadonlyArray` / `Map` / `ReadonlyMap` / `Object` / `Promise` / 動的 `interface`）・生ポインタ・Second-class 借用・関数型は非 `Sendable` とする。
   - `Channel<T>` は具象型が非 `Sendable` な場合に型注釈・型エイリアス・`new Channel<T>()` 解決時点で即 `E3009` とする（未具象の型パラメータは具象化・`spawn` 境界で検査）。
   - `spawn` 境界では、非 `Sendable` 型・再代入または変更される `let`/仮引数（`spawn` 前後を問わない）・非 `Sendable` な `this`（`class` の `this` や非 `Sendable` な `struct` の `this`）・非 `Sendable` 戻り値型（`void`/`never` 除く）・グローバル `let` および非 `readonly` `static` フィールドへの直接参照/変更（`const` グローバル / `readonly static` の `Sendable` 値・`console` は許可）をすべて `E3009` で禁止する（未再代入の `Sendable` キャプチャおよび `Sendable` な `struct` の `this` 値コピーキャプチャは許可、`Isolated` 所有権ムーブは将来の HIR 拡張で対応）。
3. **同期プリミティブとしての `Channel<T>`**:
   - `Channel<T>` 自体は例外的にスレッドセーフ（アトミック参照カウント）な同期プリミティブとして管理され、複数スレッド間でのハンドル共有が可能。受信操作は非同期環境では `await ch.recv()` による非ブロッキング待機、同期スレッドではブロッキング受信をサポート。
4. **値型のゼロコスト共有**:
   - `struct` やプリミティブ型はスレッド境界を越える際に自動的に値コピーされ、安全に並行処理可能。

---

## 5. 構文仕様例 (Syntax Showcase)

### 5.1 変数宣言 & 基本構文規則 (Variables & Syntax Rules)

* **宣言キーワード**: `let`（可変変数）と `const`（再代入不可・不変変数）のみを採用。
* **`var` および `mut` の完全排除**: JavaScript の `var` や Rust の `mut` はサポートせず（構文エラー）、変数宣言・参照・ポインタのすべてを `let` と `const` の概念で統一。
* **セミコロン `;` と改行規則 (Swift 方式)**:
  - **改行によって文が終了**するため、文末のセミコロン `;` は省略可能。
  - 1行に複数の文を並べる場合のみ、区切り文字として `;` を使用（ブロック終端 `}`、ファイル終端 `EOF` の直前も省略可）。
  - **単文分岐・ループの同一行継続**: ブロック `{}` を伴わない単文を1行で記述する場合に限り、`if` の `then` 節直後の `else`（例: `if (cond) a = 1 else a = 2`）および `do` 本体直後の `while`（例: `do x += 1 while (x < 10)`）の前でも `;` を省略して文終端とみなす（それ以外の文脈では `;` または改行が必須）。
  - JavaScript の曖昧な自動セミコロン挿入（ASI）は採用せず、コンパイラが改行位置の構文を厳格に検査。演算子などの未完行は継続行として扱い、文の境界が曖昧な改行はコンパイルエラーとして安全に排除。
* **等価演算子 (`==` と `!=`)**:
  - `==` / `!=` に統一（型の暗黙変換は禁止）。
  - 同一型同士（`void` を除く）に加え、`Option<T>`（`T?`）および生ポインタ（`*T`, `*const T`, `rawptr`）と `null` の比較、ならびに継承関係にあるクラス同士の比較を許可する。
  - **プリミティブ・値型 (`int`, `struct` 等)**: ビット/値の直接比較。
  - **文字列 (`string`)**: 文字列の内容比較（ポインタ比較ではない）。
  - **クラス (`class`)**: 参照同一性比較（同じヒープインスタンスを指しているか）。
* **基本演算子と代入式の型規則**:
  - **`+` 演算子**: 同一の数値型同士、または `string + string` の文字列連結のみ許可する（`string + int` のような暗黙の文字列変換は禁止。`.toString()` またはテンプレート文字列を使用する）。
  - **算術・剰余・べき乗・増減 (`%`, `**`, `++`, `--`)**: 整数型・浮動小数点型の両方をサポートする（二項演算は同一数値型同士のみ）。整数べき乗 `base ** exp` は左辺と同じ整数型を返し、`0 ** 0` は `1`、符号付き整数で負の指数（`exp < 0`）が渡された場合は整数除算の切り捨てと同様に `0` を返す（小数結果が必要な場合は `2.0 ** -3.0` のように浮動小数点数を使用する）。
  - **ビットシフト (`<<`, `>>`, `>>>`)**: 左辺は整数型（結果型も左辺の型）、右辺（シフト量）は任意の整数型を許容する。実行時は右辺を左辺のビット幅へ変換したうえで `rhs & (bitwidth - 1)` でマスクし（ラッピングシフト・未定義動作防止）、`>>>` は左辺の符号有無に関わらず常に論理右シフト（上位ビットを `0` 埋め）を行う。
  - **代入式 (`=`, `+=` 等)**: 式全体としては TypeScript 準拠で左辺の型 `T` を評価値として返す。
* **数値の型変換とオーバーフロー (`as` 明示キャスト)**:
  - **明示的キャスト (`as`) 必須**: 暗黙の型変換（`int` から `double` 等）は排除し、`as` キーワード（例: `x as double`）による明示的キャストを必須とする。
  - **許可される `as` キャスト規則**:
    - 同一型（`T as T`）、数値型相互（整数・浮動小数点間）、`char` ⇔ 整数型、`bool` → 整数型（整数 → `bool` は禁止、`x != 0` を使用）、数値専用 `enum` ⇔ 整数型。
    - 継承関係にあるクラス間のアップキャスト / ダウンキャスト、オブジェクト安全な `interface` との間のキャスト、`Object` と任意の非 `void`・非 `never`・非参照・非生ポインタ型との間のボックス化 / アンボックス化。
    - 生ポインタ相互（`*T` / `*const T` / `rawptr`）および `size_t` / `isize` ⇔ 生ポインタ。
    - **禁止例**: `class as rawptr` および `Object as rawptr` の直接キャスト、ならびに生ポインタと `Object` 間の変換は ORC 安全規則・C# 方式の分離により禁止（`FFI.intoRaw(obj)` を使用する）。
  - **`this` の直接再代入禁止**: `class` / `struct` のいずれにおいても、`this` 自体への直接代入・更新（`this = ...`, `this++`, `this--`）は禁止し、`this.field = ...` のみを許可する。
  - **`{integer}` 推論と直接リテラルの範囲・切り捨て規則**:
    - `x as T` は明示的な値変換であり、変換元変数 `x` の未確定 `{integer}` 型を変換先の型 `T` へ破壊的に束縛しない（変数の型は他の利用文脈またはスコープ終端のフォールバックで決定される）。ただし変換元が整数型に限られる `char` / 数値専用 `enum` へのキャスト時は `MustBeInt` 制約を付与し、`*T` / `rawptr` へのキャスト時は `size_t` 文脈と単一化する。`MustBeInt` 制約を持つ `{integer}` 式から `float` / `double` への `as` キャストも許可される。
    - 整数型または数値専用 `enum` への `as` キャストに直接の整数リテラルを用いた場合（例: `300 as byte`, `(-1) as uint`）、範囲外の値でも暗黙代入と異なり範囲エラー（`E2011`）にせず、明示的なビット切り捨て・再解釈変換として許可する。一方、`char`（Unicode スカラー値）および生ポインタ（`*T` / `rawptr`）への直接リテラルキャストにおける負数・範囲外リテラル（例: `(-1) as char`, `(-1) as rawptr`）は `E2011` とする。
  - **整数オーバーフロー**: デバッグビルドでは安全のためパニック（クラッシュ）、リリースビルドでは2の補数ラップアラウンド（最高速）。
* **テンプレート文字列 (文字列補間の脱糖)**:
  - バッククォート `` `...` `` 内の `${expr}` は、コンパイル時に自動的に `expr.toString()` を呼び出す最適化された文字列結合コードへ脱糖（Desugar）される。
* **`const` と不変性の深さ (Value vs Reference) および変更メソッド検知 (`E3003`)**:
  - **値型 (`struct`, 匿名構造体, `T[N]`)**: `const` 宣言時はスタック上のメモリ領域全体が不変となり、**フィールドや要素の書き換えもコンパイルエラー（完全不変 / Deep const）**。変更したい場合は `let` で宣言。
  - **`struct`・匿名構造体の変更メソッド自動検知**: 値型フィールド（および参照型フィールドスロット自体の再代入、`T[N]`/タプル要素変更、`.asSpan()` 呼び出し、可変 `&this`/`&this.f` 取得、別変更メソッド呼び出しの不動点伝播）を変更するメソッドを変更メソッドとみなす。一方、参照型フィールドが指す先の中身変更（`this.items.push(v)` や `this.user.name = "x"`）は Shallow const に従い非変更メソッド扱いとする。変更メソッドは `const` / `using`（スコープ終端の暗黙 `.dispose()` を除く） / `&const T` / `*const T` / `readonly` フィールド、および一時値（rvalue、例: `getPoint().add(1.0, 2.0)`）に対して呼び出すことはできない（`E3003`）。
  - **参照型 (`class`, `T[]`, ディクショナリ)**: `const` は **変数が指す参照の再代入を禁止（TypeScript準拠 / Shallow const）**。参照先のオブジェクト内部のプロパティ変更は許可される。参照先コレクションの内容変更まで型レベルで禁止したい場合は、`readonly T[]`、`ReadonlyMap<K, V>`、`ReadonlySpan<T>` を使用する。
  - **`readonly` 修飾子**: クラス内部のプロパティを不変にしたい場合は、TypeScript と同様にフィールド宣言に `readonly` を付与。また型位置では `readonly T[]` として動的配列の読み取り専用ビューを表現する。
* **厳密なブロックスコープ**: 関数スコープや変数の巻き上げ（Hoisting）は存在せず、すべての中括弧 `{}` によるブロックスコープに従う。
  - スコープを抜けたタイミングで、スタック上の値（`struct`）のデストラクタ呼び出しや、参照型（`class`）のORC参照カウント減少が決定論的に実行される。

```typescript
// 1. 変数宣言とセミコロン省略 (改行で文終了)
const PI: double = 3.1415926535
let counter = 0

// 1行に複数文を書く場合はセミコロンで区切る
let a = 1; let b = 2

// 2. 明示的キャスト (as) とテンプレート文字列 (脱糖)
let count: int = 10
let ratio: double = (count as double) / 3.0
// 内部的に "Count: " + count.toString() + ", Ratio: " + ratio.toString() へ脱糖
console.log(`Count: ${count}, Ratio: ${ratio}`)

// 3. 値型 (struct, 固定長配列): const は完全不変 (フィールド変更も禁止)
struct Point { x: double; y: double; }
const origin = Point { x: 0.0, y: 0.0 }
// origin.x = 1.0 // コンパイルエラー: const 値型のフィールドは変更不可
let pt = Point { x: 10.0, y: 20.0 }
pt.x = 30.0      // OK: let なら変更可能

// 4. 参照型 (class): const は参照の再代入禁止 (中身の変更は可)
const user = new User(1, "Alice", "admin", "hash")
user.name = "Bob" // OK: 参照先のプロパティ変更は許可
// user.id = 2    // コンパイルエラー: readonly フィールドは変更不可
// user = new User(...) // コンパイルエラー: const 変数への再代入不可

// 5. 等価比較 (==, !=)
let s1 = "hello"
let s2 = "hello"
if (s1 == s2) { // 文字列の内容比較 (true)
    console.log("Strings match")
}

if (counter < 10) {
    let message = "Counting..." // ifブロック内のみ有効
    counter += 1
    console.log(message)
}
// console.log(message) // コンパイルエラー: スコープ外

for (let i = 0; i < 5; i += 1) {
    console.log(`Index: ${i}`)
}
```

### 5.2 関数定義 & クロージャ (Functions & Closures)

* **関数型表記 (TypeScript準拠)**: `(param: Type) => ReturnType` に統一。新キーワード（`fn` 等）は導入せず、直感的な構文を維持。戻り値型が `void` の関数型（`() => void` 等）に対しては、戻り値型が `void`（または `never`）の関数・アロー関数のみ代入可能（非 `void` を返す式本体アロー関数の暗黙破棄は禁止し、ブロック本体 `() => { expr; }` を使用）。
* **無名アロー関数のジェネリクス制限とジェネリック関数値のインスタンス化**:
  - 現行の AOT 単相化モデルおよび 16 バイト Fat Pointer 表現では高階多相型（Rank-N 型）を持たないため、無名アロー関数への型パラメータ付与（`<T>(x: T) => x`）はコンパイルエラーとする。多相関数が必要な場合は名前付きジェネリック関数 `function name<T>(...)` を使用する（将来的な Rank-N 拡張の検討事項は [`future_plan_rankn.md`](future_plan_rankn.md) を参照）。
  - 一方、名前付きジェネリック関数を呼び出さずに値として参照する式（例: `let f: (x: int) => int = identity` や `arr.map(toStr)`）では、期待される関数型の文脈が存在する場合に限り、その文脈から型引数を推論・確定して単相化インスタンス化を許可する。
* **省略可能仮引数 (`param?: Type`) とデフォルト引数 (`param: Type = expr`) の規則**:
  - デフォルト値なしの省略可能仮引数 `x?: T` は、関数本体内では自動的に `T?`（`Option<T>`、すでに `Option<U>` の場合はそのまま）として扱われ、呼び出し側で省略された場合は `None` が渡される（実引数には `T` または `T?` を直接渡せる）。なお、`?` と `= default` の併用、および省略可能仮引数の後ろへの必須仮引数の配置はコンパイルエラーとする。
  - 関数・メソッド・コンストラクタの末尾または連続した仮引数に `= expr` でデフォルト値を指定でき、省略時は呼び出し側で評価・補完される（`struct` / `class` のコンストラクタでは `this` 初期化前に呼び出し側で実引数評価される）。
  - デフォルト引数式では、**自身より前に宣言された仮引数（`params[0..idx]`）および外側スコープのシンボル**を参照できる。一方、**自身および後続の仮引数への参照、ならびに `this` / `super` の参照は禁止（コンパイルエラー）**とする。
* **クロージャのメモリモデルと `struct` の `this` キャプチャ**:
  - 外側のスコープの変数をキャプチャする際、変数はコンパイラが暗黙に生成する「環境レコード」に格納される。
  - クロージャが関数の戻り値やコールバックとしてスコープ外へエスケープする場合、環境レコードは **ORC管理のヒープオブジェクト** として自動確保され、安全に寿命管理（ダングリングポインタを防止）。
  - 値型 `struct` のインスタンスメソッド内でアロー関数が `this` をキャプチャする場合は、キャプチャ時点の不変スナップショット値コピー（`ByValue`）として読み取りのみ許可し、クロージャ内での `this` フィールド変更はコンパイルエラーとする。
* **内部表現 (Fat Pointer: 16バイト)**:
  - クロージャ変数は `[関数コードポインタ (8バイト) + 環境ポインタ (8バイト)]` で表現。
  - 変数をキャプチャしない関数やトップレベル関数の場合、環境ポインタは `null` となり、ヒープ割り当ては完全にゼロ（ゼロコスト）。
* **C-FFI / ネイティブ連携の安全性**:
  - キャプチャなし関数は、C言語の標準関数ポインタ（8バイト）へ自動的に型変換されて直接渡せる。
  - キャプチャを持つクロージャを C-FFI に渡そうとした場合は、コンパイルエラーとして安全に検出・排除。

```typescript
// 1. 通常の関数宣言
function add(a: int, b: int): int {
    return a + b;
}

// 2. キャプチャなしラムダ (環境ポインタ = null、ヒープ確保ゼロ)
let multiply: (a: int, b: int) => int = (a: int, b: int): int => a * b;

// 3. 変数をキャプチャするクロージャ (環境レコードをヒープ/ORC管理)
function makeCounter(step: int): () => int {
    let count = 0;
    // count と step をキャプチャし、ORC 管理の環境オブジェクトとしてヒープ保持
    return () => {
        count += step;
        return count;
    };
}

let counter = makeCounter(2);
console.log(`Count: ${counter()}`); // 2
console.log(`Count: ${counter()}`); // 4

// 4. 高階関数への受け渡し
function apply(x: int, f: (v: int) => int): int {
    return f(x);
}
let res = apply(10, (v: int) => v * 2); // 20
```

### 5.3 クラス (`class`) と 構造体 (`struct`)

```typescript
// クラス: 参照型・ORC管理 (アクセス修飾子・readonlyの利用例)
class User {
    readonly id: ulong;      // readonly: 初期化後の変更不可
    public name: string;     // public: どこからでもアクセス・変更可能
    protected role: string;  // protected: このクラスおよびサブクラスからアクセス可能
    private passwordHash: string; // private: このクラス内のみ
    #internalToken: string;  // #: private と同等のプライベートフィールド

    constructor(id: ulong, name: string, role: string, pass: string) {
        this.id = id;
        this.name = name;
        this.role = role;
        this.passwordHash = pass;
        this.#internalToken = "secret-token";
    }

    public canAccessAdmin(): bool {
        return this.role == "admin";
    }

    // get / set アクセサプロパティ (文脈キーワード)
    public get token(): string {
        return this.#internalToken;
    }

    public set token(value: string) {
        this.#internalToken = value;
    }
}

class AdminUser extends User {
    constructor(id: ulong, name: string, pass: string) {
        super(id, name, "admin", pass);
    }

    printRole() {
        // protected なメンバにはサブクラスからアクセス可能
        console.log(`Role: ${this.role}`);
        // this.passwordHash; // コンパイルエラー: private のためアクセス不可
    }
}

// 構造体: 値型・スタック確保 (低レベル・高スループット・ゼロコストメソッド)
struct Vector2 {
    x: double;
    y: double;

    constructor(x: double, y: double) {
        this.x = x;
        this.y = y;
    }

    // 読み取り専用メソッド: 静的直接呼び出し (インライン展開・オーバーヘッドゼロ)
    public length(): double {
        return sqrt(this.x * this.x + this.y * this.y);
    }

    // フィールド変更メソッド (コンパイラが自動検知)
    public add(dx: double, dy: double) {
        this.x += dx;
        this.y += dy;
    }
}

let v1 = new Vector2(10.0, 20.0); // または Vector2 { x: 10.0, y: 20.0 }
v1.add(5.0, 5.0);                 // OK: let 宣言なので変更メソッドを呼出可能

const v2 = Vector2 { x: 3.0, y: 4.0 };
console.log(`Length: ${v2.length()}`); // OK: 読み取り専用メソッドは呼出可能
// v2.add(1.0, 1.0);               // コンパイルエラー: const 変数への変更メソッド呼び出しは不可

// 構造体: 固定長配列のインライン展開 (C-ABI互換)
struct Matrix4x4 {
    data: float[16]; // 固定長配列値型 (インライン展開)
}
// struct SubMatrix extends Matrix4x4 {} // コンパイルエラー: struct の継承は禁止
```

* **構造体 (`struct`) の初期化と `new` 規則**:
  - 構造体リテラル `Struct { field: val, ... }` では、デフォルト初期値を持つフィールドは省略可能であり、同一型によるスプレッド構文（`...base`）で残りのフィールドを補完できる。
  - 明示的な `constructor` を定義した `struct` のみ `new Struct(...)` で生成でき、`constructor` を持たない `struct` に対する `new` はコンパイルエラーとなる（`Struct { ... }` を使用する）。
* **クラス (`class`) の暗黙コンストラクタと継承規則**:
  - 明示的な `constructor` を持たない `class` を `new` する場合、TypeScript/JavaScript 準拠で直近の基底クラスのコンストラクタシグネチャを継承する（基底にも明示 `constructor` がなければ 0 引数コンストラクタとなる）。

### 5.4 低レベル・ポインタ操作, C-FFI & 決定論的解放 (defer / using)

* **`defer` 文 (Go / Swift / Zig 方式)**:
  - ブロックスコープを抜ける際（正常終了、`try` による早期リターン、エラー等）に必ず実行される後処理コードを登録。
  - C言語の生ポインタ解放（`free`）やミューテックスのアンロックなどに最適。同一スコープに複数ある場合は後入れ先出し（LIFO）で実行。
* **`using` 宣言 (TypeScript 5.2 / C# 方式)**:
  - `Disposable` インターフェース（`.dispose(): void`）を実装したクラスインスタンスに対して使用。
  - スコープを抜けた瞬間にコンパイラが自動的に `.dispose()` を呼び出し、リソースを安全・確実に解放。

```typescript
// 1. C標準ライブラリのバインディング
extern "C" {
    function puts(s: *const ubyte): int
    function malloc(size: size_t): rawptr
    function free(ptr: rawptr)
}

// 2. defer による低レベルメモリ解放
function processBuffer(): Result<void, string> {
    let buf = unsafe { malloc(1024) }
    defer unsafe { free(buf) } // スコープを抜ける際に必ず実行される

    // 早期リターンやエラーが発生しても buf は確実に解放される
    return Ok(())
}

// 3. using による Disposable オブジェクトの自動解放 (TS 5.2 準拠)
interface Disposable {
    dispose(): void
}

class FileHandle implements Disposable {
    path: string
    constructor(path: string) { this.path = path }
    dispose() {
        console.log(`Closing file: ${this.path}`)
    }
}

function readFileSafely() {
    using file = new FileHandle("data.txt")
    // スコープを抜けた瞬間に自動的に file.dispose() が実行される
}

// 4. Reference (&T / &const T) and Raw Pointer (*T / *const T) operations
function increment(target: &int) {
    *target += 1
}

function printValue(target: &const int) {
    console.log(`Value: ${*target}`)
}

let val: int = 42
const fixedVal: int = 10

increment(&val)        // OK: 'val' is declared with 'let', can pass as mutable reference '&int'
printValue(&val)       // OK: 'let' variable can also pass as immutable reference '&const int'
printValue(&fixedVal)  // OK: 'const' variable can pass as '&const int'
// increment(&fixedVal) // Compile Error: cannot pass 'const' variable to mutable reference '&int'

let ptr: *int = &val
// Dereferencing raw pointer requires unsafe
unsafe {
    *ptr = 100
}
console.log(`Modified: ${val}`) // 100
```

### 5.5 モジュールシステム (Module System: ES Modulesスタイル)

* **ファイル＝モジュール**: 各 `.inh` ファイルが独立したスコープ（モジュール境界）を持つ。
* **`namespace` の完全排除**: TypeScriptの `namespace` キーワードはサポートせず、構文と名前空間解決をシンプルに保つ。
* **`export` による公開**: 他ファイルから利用したい型（`class`, `struct`, `interface`, `enum`, `type`）や関数・定数・変数に `export` を付与。宣言公開のほか、名前付きエクスポート `export { A, B as C }`（インポート済みシンボルの再エクスポート含む）、直接再エクスポート `export { A, B as C } from "./other"`、`export default expr`（1 モジュール最大 1 個）をサポートする。
  - `export default` が単一識別子で型・関数・クラス・enum・変数を直接指す場合、その元シンボル自体を `default` としてリンクする（`import MyClass from "./m"; new MyClass()` 等が可能）。それ以外の式は公開 `const` 値シンボルとして扱う。
* **`import` による参照**: 名前付き `import { A, B as C } from "./math"`、名前空間 `import * as Math from "./math"`（値・型注釈・構造体生成・`new`・静的メンバ・`enum` バリアント・パターン照合すべてで利用可能）、デフォルト併用 `import DefaultItem, { A } from "./item"`、副作用インポート `import "./init"` をサポートする。
* **インポートバインディングの不変性**: ES Modules 準拠で、他モジュールからインポートした `export let` 変数はインポート側では読み取り専用ライブバインディングとし、直接再代入・可変参照 `&x`・値型変更メソッド呼び出しはコンパイルエラーとする（変更は定義元モジュールの関数経由で行う）。参照型 `class` インスタンスのフィールド変更は許可する。
* **公開シグネチャ内の非 `export` 型**: TypeScript / ES Modules 方式に従い、非 `export`（モジュール内限定）の型を `export` 宣言の引数・戻り値・公開フィールド等のシグネチャに含めることは許可する。
* **循環インポートの禁止**: 自己インポートを含むすべての循環インポートは、トポロジカルな解析・初期化順を確定するためコンパイルエラー（`E5002`）とする。

```typescript
// math.inh
export const PI: double = 3.1415926535;

export function add(a: int, b: int): int {
    return a + b;
}

export struct Point {
    x: double;
    y: double;
}

// export を付けないシンボルはモジュール内限定（private）
function internalHelper() {
    // ...
}
```

```typescript
// main.inh
import { PI, add, Point } from "./math";

function main(): int {
    let pt = Point { x: 0.0, y: PI };
    let sum = add(10, 20);
    console.log(`Sum: ${sum}`);
    return 0;
}
```

### 5.6 列挙型・直和型 & エラーハンドリング (Enums & Error Handling)

* **直和型 `enum` の定義**: ペイロードを持つケースと持たないケースを混在可能。
* **エラーハンドリング (`Result<T, E>`)**: 失敗の可能性がある処理は `Result<T, E>` を返す。
* **`try` 式による早期リターン (`Result<T, E>` 専用)**:
  - `let val = try expr;`
  - 対象が `Ok(v)` であれば値 `v` を取り出す。
  - 対象が `Err(e)` であれば、現在の関数から即座に `Err(e)` を `return` する（Rust の `expr?` と同等の挙動）。
  - 囲む関数のエラー型 `E_outer` とは `is_assignable(E_inner, E_outer)` の代入互換を許可する。戻り値型を省略した非再帰関数内でも `Result` 戻り値推論に参加でき、`async` 関数内では `Promise<Result<_, E>>` に対応する。
  - 記号 `?` と重複せず、JavaScript/TypeScript の既存キーワード `try` の直感を踏襲。
* **呼び出し側でのハンドリング**: 拡張 `switch` による完全網羅パターンマッチングや、`.unwrapOr()` による既定値フォールバック。

```typescript
// 1. 直和型 (代数的データ型) の定義
enum WebEvent {
    PageLoad,
    KeyPress(char),
    Click(x: int, y: int),
    Message(string),
}

// 2. 単純な数値列挙型 (C言語互換)
enum FileError {
    NotFound = 1,
    PermissionDenied = 2,
}

// 1. Result を返す関数
function readFile(path: string): Result<string, FileError> {
    if (path == "") {
        return Err(FileError.NotFound);
    }
    return Ok("file content...");
}

// 2. try 式によるエラー伝播
function loadConfig(): Result<string, FileError> {
    // readFile が Err を返した時点で自動的に呼び出し元へ Err が早期リターンされる
    let content = try readFile("config.json");
    console.log("Config loaded successfully.");
    return Ok(content);
}

// 3. switch 式によるハンドリング
function run() {
    switch (loadConfig()) {
        case Ok(let cfg):
            console.log(`Config: ${cfg}`);
        case Err(let err) when err == FileError.NotFound:
            console.log("Config file not found, using default.");
        case Err(let err):
            console.log("Failed to load config.");
    }

    // またはフォールバック値を取得
    let safeContent = readFile("test.txt").unwrapOr("default");
}
```

### 5.7 パターンマッチング (拡張 switch 構文)

* **`match` キーワードの不採用**: TypeScript/JavaScript の既存文法との親和性を保つため、`switch` をそのまま拡張。
* **フォールスルーの排除**: 各 `case` は自動で break され、明示的な `break;` の記述は不要。
* **ガード節 (`when`)**: C# や JavaScript の TC39 提案に準拠し、`case ... when 条件:` で追加の条件判定を記述。
* **文 (Statement) と 式 (Expression) の両対応**:
  - 文としてのブロック実行（`case パターン: ...`）
  - 式としての値返却（`let x = switch (val) { case パターン => 式, ... };`）
* **網羅性検査（Exhaustiveness Checking）とパターン規則**:
  - **網羅性**: Maranget パターン行列アルゴリズムでネスト・タプル・構造体パターンまで厳密に検査し、到達不能アームは警告（`W1002`）を出力する（`when` ガード付きアームは網羅性へ不算入）。`enum` / `Option` / `Result` / `bool` は文・式ともに網羅必須とし、開放型（`int` / `string` / `class` 等）は `switch` 式では `default`（または反駁不能パターン）必須、`switch` 文では省略可とする。
  - **修飾子なし束縛と単一識別子**: `case Ok(v):` や `case Point { x }:` のように `let` / `const` を伴わない束縛は **`const`（不変）** とする。単一識別子パターン（修飾子なし）は照合対象が `enum` かつ一致するユニットバリアントを持つ場合はバリアント照合として解決し、それ以外は新規 `const` 束縛とする。
  - **`struct` パターン**: C# / TypeScript 準拠で `...` を省略した部分一致を許可する（`...` の明示記述も許容）。
* **オブジェクト分割代入 (`let { a, b = 10, ...rest } = expr;`)**:
  - 匿名構造体・`struct`・`class`・`interface`（可視フィールド/getter）に加え、`Map<string, V>` / `ReadonlyMap<string, V>` に対応する。
  - `...rest` は匿名構造体・`struct` では残余フィールドからなる匿名構造体、`Map` / `ReadonlyMap` では `Map<string, V>` を生成する（`class` / `interface` での `...rest` はコンパイルエラー）。
  - デフォルト値 `= expr` は `Option<T>`・任意プロパティ（`x?: T`）・`Map` の `V?` をアンラップする用途専用とし、非 `Option` プロパティへの `= expr` 付与はコンパイルエラーとする。

```typescript
// 1. 式としてのパターンマッチ（Result / enum の分解）
let statusMessage = switch (result) {
    case Ok(let data) => `Data: ${data}`,
    case Err(let err) when err.isFatal => "Fatal error!",
    case Err(let err) => `Error: ${err.message}`,
};

// 2. 文としてのパターンマッチ（構造体・プロパティパターン）
struct Point {
    x: int;
    y: int;
}

let pt = Point { x: 0, y: 10 };

switch (pt) {
    case Point { x: 0, y: 0 }:
        console.log("原点");
    case Point { x: 0, y: let y } when y > 0:
        console.log(`正のY軸: ${y}`);
    case Point { x: let x, y: let y }:
        console.log(`座標: (${x}, ${y})`);
    default:
        console.log("その他");
}
```

### 5.8 ジェネリクス構文例 (Generics Showcase)

```typescript
// 1. ジェネリックなスタッククラス
class Stack<T> {
    private items: Array<T>;

    constructor() {
        this.items = new Array<T>();
    }

    push(item: T) {
        this.items.push(item);
    }

    pop(): T? {
        return this.items.pop();
    }
}

// 2. 型制約を持つジェネリック関数
interface Comparable {
    compareTo(other: Self): int;
}

function max<T extends Comparable>(a: T, b: T): T {
    return a.compareTo(b) >= 0 ? a : b;
}

// 3. ジェネリックな値型構造体
struct Pair<T, U> {
    first: T;
    second: U;
}

let numPair = Pair { first: 10, second: 20 }; // デフォルトで Pair<double, double> に型推論 (整数文脈があれば Pair<int, int>)
```

### 5.9 配列・スライス構文例 (Arrays Showcase)

```typescript
// 1. 可変長動的配列 (型推論: 単体では double[]、後続の sub1: int[] からの逆推論により int[]、ヒープ/ORC管理)
let dynamicArr = [1, 2, 3, 4, 5];
dynamicArr.push(6);
console.log(`Dynamic Length: ${dynamicArr.length}`); // 6

// 2. 固定長配列 (型明示: int[5]、スタック確保値型・ヒープ確保ゼロ)
let fixedArr: int[5] = [10, 20, 30, 40, 50];
console.log(`Fixed Element: ${fixedArr[0]}`);

// 3. .slice() メソッドによる切り出し (シャローコピー: 新しい配列 T[] を生成)
function sum(arr: int[]): int {
    let total = 0; // 後続の += arr[i] / return total から int に逆推論
    for (let i = 0; i < arr.length; i += 1) { // arr[i] の添字利用から i も int に逆推論
        total += arr[i];
    }
    return total;
}

// 動的配列・固定長配列どちらも .slice() で新しい動的配列として切り出し可能
let sub1: int[] = dynamicArr.slice(1, 4); // [2, 3, 4] (新しい int[] を生成)
let sub2: int[] = fixedArr.slice(0, 3);    // [10, 20, 30] (固定長から新しい int[] を生成)

sum(sub1);
sum(fixedArr.slice(2)); // 引数で直接 slice() しても安全に受け渡し可能

// 4. 部分文字列の取得と文字アクセス (文字単位・新しい string を生成)
let text = "Hello, Incolith!";
let greeting: string = text.substring(0, 5); // "Hello" (文字単位で新しい string を生成)
let ch: char = text[0];                 // 'H' (O(1) アクセス)
```

### 5.10 オブジェクトリテラルとディクショナリ構文例 (Object Literals & Dictionaries Showcase)

```typescript
// === 1. 匿名構造体: { key: value } (値型・スタック・最高速) ===

// 1.1 基本定義とスプレッド構文
let point2D = { x: 10, y: 20 };
// スプレッド構文で新しい匿名構造体型 { x: double, y: double, z: double } を合成
let point3D = { ...point2D, z: 30 };
console.log(`Point3D: (${point3D.x}, ${point3D.y}, ${point3D.z})`);

// 1.2 関数・メソッドを含むオブジェクトと interface 適合
interface ClickListener {
    onClick(x: int, y: int): void;
}

function register(listener: ClickListener) {
    listener.onClick(10, 20);
}

// クラスを作らず即席で interface を満たす (動的 interface に渡す際に自動ボックス化され安全)
register({
    onClick(x: int, y: int) {
        console.log(`Clicked: (${x}, ${y})`);
    }
});


// === 2. ディクショナリ型: { "key": value } (参照型・ヒープ・動的) ===

let config = { "host": "localhost", "port": "8080" };

// ドット記法・ブラケット記法の両方でアクセス・追加・更新
config.port = "9000";             // 更新
config["timeout"] = "30";         // ブラケット記法で新規プロパティ追加

// 参照時の戻り値型は V? (Option<V>) となり、?? や ?. で安全に扱える
let host: string = config.host ?? "127.0.0.1"; // 存在しない場合のフォールバック
console.log(`Host: ${host}`);

// 組み込みメンバ (size 等) とキー名が衝突する場合はブラケット記法を使用
config["size"] = "large";
console.log(`Map elements: ${config.size}`);    // 組み込みプロパティ (要素数)
console.log(`Key 'size': ${config["size"]}`);   // キー "size" の値

// delete 演算子による動的削除
delete config.timeout;
delete config["port"];
```

### 5.11 非同期処理 & スレッド並列 (Async/Await, Spawn & Channels)

* **`async` / `await` (スタックレスコルーチン)**:
  - `new Promise<T>()` の直接生成は禁止（`E2005`、`async` 関数呼び出しおよび `spawn` 生成専用）。
  - 明示戻り値型は `Promise<T>` 必須（非 `Promise` は `E2001`、型述語戻り値 `x is T` は `E1008` で禁止）。戻り値型を省略した非再帰 `async` 関数は、本体から `T`（値付き `return` がなければ `void`）を推論して自動的に `Promise<T>` でラップする。
  - **厳格戻り値型付け（暗黙フラット化なし）**: `async` 本体内の `return expr` は常に内側型 `T` に対して検査し、別の `Promise<T>` を返す場合は明示的に `return await expr` を要求する。
  - `await expr` は `async` 関数・メソッド・アロー・匿名構造体メソッド内および **モジュールトップレベル文**（ES Modules / TypeScript 準拠）で使用可能とし、`defer` 内・デフォルト引数内・フィールド初期化子・通常の同期関数内での使用は `E3006` で禁止する。`expr` の型が `Promise<T>` であることを検査し（違反は `E2005`）、式全体の型として `T` を返す。
  - **安全性制約**: `async` 関数の仮引数での Second-class 借用（`&T`, `&const T`, `Span<T>`, `ReadonlySpan<T>`）は `E3007` で禁止する。`struct` / 匿名構造体の `async` メソッドは許可するが、`this` は値コピースナップショット扱いとし、本体内での `this` 書き換え・可変 `&this`（`E3002`）および変更メソッド呼び出し（`E3003`）を禁止する。
  - 同一スレッド（イベントループ）内で動作するため、ORCの参照カウントは非アトミックのまま最高速に処理される。
* **`spawn` (CPU並列タスク実行)**:
  - 被演算子は 0 引数関数型 `() => T` の **直接のクロージャリテラル** または **トップレベル/静的関数参照** のみ許可し（キャプチャ有無が静的に不明な一般の関数型変数/式は `E3009`）、ワーカースレッド（スレッドプール）に計算タスクをオフロードして `Promise<T>` を返却する（`() => Promise<T>` を渡した場合は 1 段階フラット化して `Promise<T>` を返す）。
  - メインスレッドはブロックされず、`await` で結果を回収可能。
  - 現行の静的 Sendable 検査規則（4.3 参照）により、非 `Sendable` なキャプチャ/戻り値型、再代入される `let` 変数のキャプチャ、およびグローバル `let` / 非 `readonly` `static` フィールドへの直接アクセスは `E3009` となる。
* **`Channel<T>` (所有権ムーブ通信)**:
  - スレッド間でデータを安全にストリーミング送受信するためのパイプライン。

```typescript
// 1. async / await による非同期 I/O 処理
async function fetchUserData(userId: ulong): Promise<string> {
    console.log(`Fetching user ${userId}...`)
    // 非同期I/O呼び出し (スレッドをブロックしない)
    let res = await httpGet(`https://api.example.com/users/${userId}`)
    return res.body
}

// 2. spawn によるマルチコア CPU 並列計算
function computeHeavyTask(dataSize: int): int {
    let sum = 0
    for (let i = 0; i < dataSize; i += 1) {
        sum += i
    }
    return sum
}

// 3. Channel によるスレッド間データ通信
async function main() {
    // 3.1 非同期関数の呼び出し
    let userPromise = fetchUserData(100)

    // 3.2 spawn で別コアに重い計算を投げる (戻り値は Promise<int>)
    let calcTask1 = spawn(() => computeHeavyTask(1000000))
    let calcTask2 = spawn(() => computeHeavyTask(2000000))

    // 3.3 チャンネルを用いたストリーミング通信
    let ch = new Channel<string>()
    spawn(() => {
        // ワーカースレッドからメッセージ送信 (所有権ムーブ)
        ch.send("Worker task completed!")
    })

    // メインスレッドで await して順次回収
    let userData = await userPromise
    let result1 = await calcTask1
    let result2 = await calcTask2
    let message = await ch.recv()

    console.log(`User: ${userData}, Results: ${result1}, ${result2}, Msg: ${message}`)
}
```

---

## 6. コンパイラパイプライン (Compiler Pipeline)

```mermaid
flowchart TD
    Src["Source Code (*.inh)"] --> Lexer["Lexer (字句解析)"]
    Lexer -->|"トークン列 (Tokens)"| Parser["Parser (構文解析)"]
    Parser -->|"抽象構文木 (AST)"| TypeCheck["Type Checker & Semantic Analysis<br/>(型推論・インターフェース適合検査)"]
    TypeCheck --> IRGen["Incolith HIR / MIR<br/>(ORC ライフタイム解析・デストラクタ挿入)"]
    IRGen --> LLVMGen["LLVM IR Generator<br/>(.ll / .bc 生成)"]
    LLVMGen --> Clang["LLVM Backend / Clang Linker<br/>(機械語最適化・リンク)"]
    Clang --> Out["Executable Binary (*.exe / ELF)"]
```

---

## 7. 実装ステップ・ロードマップ (Milestones)

1. **フェーズ 1: コアパーサーとAST (Minimal Lexer/Parser)**
   - 四則演算、変数宣言 (`let`/`const`)、基本型 (`int`, `double`) の字句・構文解析。
   - LLVM IR 生成による `main` 関数のリターンコード出力・基本計算。
2. **フェーズ 2: 制御構文と関数 (Control Flow & Functions)**
   - `if` / `while` / `for`、ユーザー定義関数、標準出力呼び出し (`console.log` / C `printf`)。
3. **フェーズ 3: 構造体・クラスとハイブリッド型システム**
   - `struct`（値型・スタック）と `class`（参照型・コンストラクタ）のメモリレイアウト。
   - `interface` と構造的型付け（まずは静的単相化／ジェネリクス展開）。
4. **フェーズ 4: メモリ管理 (ARC / ORC)**
   - 文字列 (`string`) の導入、デストラクタの自動挿入 (`=destroy`)、ムーブセマンティクス。
   - 循環参照検出器の実装。
5. **フェーズ 5: 低レベル機能 & エコシステム**
   - 生ポインタ (`*T`)、`unsafe` ブロック、C-FFI (`extern "C"`)。
   - パッケージマネージャ・ビルドツールの検討。
