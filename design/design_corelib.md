# Incolith コアライブラリ仕様書 (`incolith_core` / Minimal Prelude)

## 1. 概要 & インポート規則 (Overview)

本ドキュメントは、すべての Incolith ソースファイルに自動的にインポートされる **最小コア（Prelude）** の型・インターフェース・組み込み関数を定義する。  
主に意味解析器（`incolith_sema`）の型検査・型推論・構文脱糖（Desugaring）が直接依存する最小限の契約を固定することを目的とする。

* **ライブラリ名称**: コアライブラリのバイナリ／モジュール名称は `incolith_core` とする。
* **自動インポート (Prelude)**: 通常の `.inh` ファイルでは `import` 文を書かずに本仕様の型・バリアント・組み込み関数をそのまま参照できる。
* **明示的インポート**: 名前衝突の回避や明示的な参照を行う場合は、ES Modules 形式でインポートする。
  ```typescript
  import * as Core from "incolith_core"
  import { Object, Option, Result } from "incolith_core"
  ```
* **非対象範囲**: ファイル I/O、ネットワーク、正規表現、文字列エンコーディング変換（UTF-8 等への変換は `TextEncoder` / `TextDecoder` 等の専用クラスで提供）、高度なコレクション、C-FFI ユーティリティ（`incolith:ffi` の `FFI.*` / `c_int` 等）は自動 Prelude には含めず、明示インポートする標準ライブラリ側で定義する。

### Prelude における型階層と構文連携

```mermaid
flowchart BT
    Prim["プリミティブ型 (int, double, bool, char 等)"] --> ValueType["ValueType (概念的派生 / 値型)"]
    Option["Option&lt;T&gt; (T? / Some, None)"] --> ValueType
    Result["Result&lt;T, E&gt; (Ok, Err)"] --> ValueType
    FixedArr["固定長配列 T[N]"] --> ValueType
    CString["CString / VaList"] --> ValueType
    ValueType --> Obj["Object (エイリアス: object)"]

    Str["string (フレキシブル文字列 / ORC)"] --> Obj
    Arr["Array&lt;T&gt; (T[] / ORC)"] --> Obj
    Map["Map&lt;K, V&gt; (ディクショナリ / ORC)"] --> Obj
    Async["Promise&lt;T&gt; / Channel&lt;T&gt;"] --> Obj
    UserClass["ユーザー定義 class"] --> Obj
```

---

## 2. 統一基底型 (`Object` / `object`)

すべてのクラスが暗黙的に継承し、プリミティブ型・`struct`・`enum` も概念的に派生する統一型階層の頂点型（エイリアス: `object`）。  
プリミティブ型や値型に対するメソッド呼び出しは、コンパイラにより非ボックス化・静的直接呼び出し（Devirtualization）へ最適化される（[`design.md`](design.md) 3.2）。

### 1. コンストラクタ

* `public constructor()`

### 2. メソッド

| メソッド         | Incolith シグネチャ                   | 説明                                                                                                             |
| :--------------- | :---------------------------------- | :--------------------------------------------------------------------------------------------------------------- |
| `.equals()`      | `public equals(other: Object): bool` | 指定したオブジェクトが現在のオブジェクトと等しいかどうかを判定する。既定実装は参照同一性比較（値型では値比較）。 |
| `.getHashCode()` | `public getHashCode(): int`         | 現在のオブジェクトのハッシュコードを返す（`Map` のキー計算等で使用）。                                           |
| `.toString()`    | `public toString(): string`         | 現在のオブジェクトの文字列表現を返す。テンプレート文字列 `` `${expr}` `` の脱糖先および `console.log` / `console.write` 出力で使用。 |

---

## 3. プリミティブ型の最小メンバ

以下のプリミティブ型は字句・構文上の組み込み型であり、意味解析上は `Object` から派生する `ValueType` を暗黙的に継承した値型（`プリミティブ型` → `ValueType` → `Object`）として扱う。  
そのため `Object` の標準メンバを利用でき、コンパイル時は非ボックス化および静的直接呼び出しへ最適化される。

* **符号付き整数**: `byte` (`i8`), `short` (`i16`), `int` (`i32`), `long` (`i64`), `isize`
* **符号なし整数**: `ubyte` (`u8`), `ushort` (`u16`), `uint` (`u32`), `ulong` (`u64`), `size_t` (`usize`)
* **浮動小数点数**: `float` (`f32`), `double` (`f64`)
* **その他**: `bool`, `char` (UTF-32 Unicode スカラー値: 4バイト)

### 最小サポートメンバ

| メソッド         | シグネチャ（型 `P` に対して）       | 説明                                                                         |
| :--------------- | :---------------------------------- | :--------------------------------------------------------------------------- |
| `.equals()`      | `public equals(other: Object): bool` | 値による等価比較（同一型同士はオーバーロード／静的解決で非ボックス化比較）   |
| `.getHashCode()` | `public getHashCode(): int`         | 値からハッシュコードを算出                                                   |
| `.toString()`    | `public toString(): string`         | 数値・真偽値・文字を標準文字列表現へ変換（例: `42.toString()` $\to$ `"42"`） |

---

## 4. 文字列 (`string`) と C 文字列ラッパー (`CString`)

### 4.1 `string`（参照型・ORC管理・不変）

PEP 393 風のフレキシブル内部表現（1/2/4 バイト幅）を持つ不変文字列型（[`design.md`](design.md) 3.3, 5.9、[`design_ffi.md`](design_ffi.md) 4.4）。

#### プロパティ & 添字アクセス

| メンバ    | シグネチャ                    | 説明                                                                 |
| :-------- | :---------------------------- | :------------------------------------------------------------------- |
| `.length` | `public readonly length: int` | 文字（Unicode コードポイント）数を $O(1)$ で返す                     |
| `str[i]`  | `index(i: int): char`         | `i` 番目の文字を $O(1)$ で取得する（読み取り専用、範囲外はパニック） |

#### インスタンスメソッド & 静的メソッド

| メソッド               | シグネチャ                                             | 説明                                                                                                                    |
| :--------------------- | :----------------------------------------------------- | :---------------------------------------------------------------------------------------------------------------------- |
| `.substring()`         | `public substring(start: int, end?: int): string`      | 文字単位で部分文字列を切り出し、新しい `string` を返す                                                                  |
| `.toCString()`         | `public toCString(): CString`                          | NUL 終端（`\0`）付き UTF-8 バッファを保持する RAII 値型 `CString` を生成する                                            |
| `string.fromCString()` | `public static fromCString(ptr: *const ubyte): string` | NUL 終端 C 文字列（UTF-8）を検証・コピーして新しい `string` を構築する（`unsafe` コンテキストまたはポインタ妥当性前提） |
| `Object` 継承メンバ    | `.equals()`, `.getHashCode()`, `.toString()`           | 文字列内容に基づく等価比較・ハッシュ計算・自身の返却                                                                    |

### 4.2 `struct CString`（RAII 値型・スタック所有）

C-FFI への文字列受け渡し用バッファを所有する値型構造体（[`design_ffi.md`](design_ffi.md) 4.4）。スコープ脱出時にデストラクタで内部バッファを自動解放する。

| メンバ     | シグネチャ                       | 説明                                                                                                         |
| :--------- | :------------------------------- | :----------------------------------------------------------------------------------------------------------- |
| `.asPtr()` | `public asPtr(): *const ubyte`   | NUL 終端バイト列の先頭不変ポインタを返す（一時式 `s.toCString().asPtr()` の変数束縛は `incolith_sema` で禁止） |
| `.length`  | `public readonly length: size_t` | 末尾の NUL バイトを除いた UTF-8 バイト長を返す                                                               |

---

## 5. 判別共用体 (`Option<T>` / `Result<T, E>`)

`Option<T>` と `Result<T, E>` は言語組み込みの直和型（`enum`・値型）として定義され、バリアント **`Some` / `None` / `Ok` / `Err`** も Prelude スコープへ直接公開される（[`design.md`](design.md) 3.4, 5.6、[`design_type_inference.md`](design_type_inference.md) 3.4）。

### 5.1 `enum Option<T>`（構文糖衣: `T?`）

```typescript
enum Option<T> {
    None,
    Some(T),
}
```

* **構文連携**:
  * 型表記 `T?` は `Option<T>` と完全に同一。
  * `null` リテラルは `Option<T>` 文脈において `Option.None` として解釈される（生ポインタ文脈では NULL ポインタ）。
  * オプショナルチェーン `?.`、Null 合体 `??`、非 Null アサーション `!`、`if (x != null)` フロー絞り込み、`switch` 網羅性検査の対象。

| メソッド      | シグネチャ                            | 説明                                                        |
| :------------ | :------------------------------------ | :---------------------------------------------------------- |
| `.isSome()`   | `public isSome(): bool`               | `Some` バリアントであれば `true`                            |
| `.isNone()`   | `public isNone(): bool`               | `None` バリアントであれば `true`                            |
| `.unwrap()`   | `public unwrap(): T`                  | `Some(v)` の値を返す。`None` の場合はパニック               |
| `.unwrapOr()` | `public unwrapOr(defaultValue: T): T` | `Some(v)` の値を返し、`None` の場合は `defaultValue` を返す |

### 5.2 `enum Result<T, E>`

```typescript
enum Result<T, E> {
    Ok(T),
    Err(E),
}
```

* **構文連携**:
  * `try expr` 式は `expr: Result<T, E>` を評価し、`Ok(v)` なら式の結果として `v: T` を返し、`Err(e)` なら包含関数の戻り値型 `Result<_, E>` へ `Err(e)` を早期リターンする。
  * `switch` 式／文の網羅性検査対象。

| メソッド      | シグネチャ                            | 説明                                                     |
| :------------ | :------------------------------------ | :------------------------------------------------------- |
| `.isOk()`     | `public isOk(): bool`                 | `Ok` バリアントであれば `true`                           |
| `.isErr()`    | `public isErr(): bool`                | `Err` バリアントであれば `true`                          |
| `.unwrap()`   | `public unwrap(): T`                  | `Ok(v)` の値を返す。`Err` の場合はパニック               |
| `.unwrapOr()` | `public unwrapOr(defaultValue: T): T` | `Ok(v)` の値を返し、`Err` の場合は `defaultValue` を返す |

---

## 6. コレクション型 (`Array<T>`, `T[N]`, `Map<K, V>`)

### 6.1 可変長動的配列 `class Array<T>`（構文糖衣: `T[]`）

ヒープ確保・ORC 管理の動的配列（[`design.md`](design.md) 3.6, 5.8, 5.9、[`design_type_inference.md`](design_type_inference.md) 3.1, 3.2, 5.2）。

#### コンストラクタ・プロパティ・添字

| メンバ        | シグネチャ                    | 説明                                         |
| :------------ | :---------------------------- | :------------------------------------------- |
| `constructor` | `public constructor()`        | 空の動的配列を生成する                       |
| `.length`     | `public readonly length: int` | 現在の要素数を返す                           |
| `arr[i]`      | `index(i: int): T`            | 要素の読み取り／書き換え（範囲外はパニック） |

#### 最小メソッド

| メソッド   | シグネチャ                                 | 説明                                                                                  |
| :--------- | :----------------------------------------- | :------------------------------------------------------------------------------------ |
| `.push()`  | `public push(item: T): void`               | 末尾に要素を追加する                                                                  |
| `.pop()`   | `public pop(): T?`                         | 末尾要素を取り出して返す。空配列の場合は `None`                                       |
| `.slice()` | `public slice(start: int, end?: int): T[]` | 指定範囲をシャローコピーした新しい動的配列 `T[]` を返す                               |
| `.map()`   | `public map<U>(fn: (item: T) => U): U[]`   | 各要素にコールバック関数を適用した新しい配列 `U[]` を返す（アロー関数文脈推論の対象、`ReadonlyArray<T>` でも同一シグネチャを提供） |

### 6.2 固定長配列 `T[N]`（スタック値型・C-ABI 互換）

コンパイル時定数長 `N` を持つスタック配置の値型配列（[`design.md`](design.md) 3.6, 5.9）。`const` 宣言時は要素書き換え不可（Deep const）。

| メンバ     | シグネチャ                                 | 説明                                                                 |
| :--------- | :----------------------------------------- | :------------------------------------------------------------------- |
| `.length`  | `public readonly length: int`              | コンパイル時定数 `N` を返す                                          |
| `arr[i]`   | `index(i: int): T`                         | 要素の読み取り／書き換え（`let` 時のみ書き込み可、範囲外はパニック） |
| `.slice()` | `public slice(start: int, end?: int): T[]` | 指定範囲を切り出した新しい動的配列 `T[]`（ヒープ/ORC）を返す         |

* **長さ・添字型の統一規則**: コレクションおよび文字列の長さ（`.length` / `.size`）と添字（`[i]` / `slice` / `substring`）は `int` で統一する（[`design_type_inference.md`](design_type_inference.md) 2.1 の `for (let i = 0; i < arr.length; i += 1)` における `int` 逆推論と整合。負値・範囲外アクセスは実行時パニック）。

### 6.3 ディクショナリ `class Map<K, V>`（リテラル `{ "key": val }` の実体: `Map<string, V>`）

文字列キーのオブジェクトリテラル `{ "key": value }` によって生成される動的ハッシュマップ（参照型・ORC管理、[`design.md`](design.md) 3.7, 5.10、[`design_dictionaries_type.md`](design_dictionaries_type.md)）。

#### コンストラクタ・プロパティ・アクセス構文

| メンバ                               | シグネチャ                    | 説明                                                        |
| :----------------------------------- | :---------------------------- | :---------------------------------------------------------- |
| `constructor`                        | `public constructor()`        | 空のマップを生成する                                        |
| `.size`                              | `public readonly size: int`   | 格納されているキー・値ペアの個数を返す                      |
| `map[key]` / `map.key` (読取)        | `get(key: K): V?`              | 値が存在すれば `Some(v)`、未存在なら `None`（`null`）を返す |
| `map[key] = v` / `map.key = v`       | `set(key: K, value: V): void`  | キーに対する値を追加または上書きする                        |
| `delete map[key]` / `delete map.key` | `delete(key: K): bool`         | 該当キーを削除する（存在し削除できたら `true`）             |

* **名前衝突ルール（`Map<string, V>` のドット記法）**: ドット記法では組み込みメンバ（`.size`, `.set()`, `.has()`, `.delete()`, `.keys()`, `.values()`, `.clear()`, `.toString()` 等）がキーより優先される。組み込み名と衝突するキーへはブラケット記法（`map["size"]`）でアクセスする。

#### 最小メソッド

| メソッド    | シグネチャ                              | 説明                                               |
| :---------- | :-------------------------------------- | :------------------------------------------------- |
| `.set()`    | `public set(key: K, value: V): void`    | 指定キーに対する値を追加または上書きする           |
| `.has()`    | `public has(key: K): bool`              | 指定キーが存在するかを判定する（`ReadonlyMap<K, V>` でも提供） |
| `.delete()` | `public delete(key: K): bool`           | 指定キーを削除し、削除が行われた場合 `true` を返す |
| `.keys()`   | `public keys(): K[]`                    | 登録されている全キーを新しい配列 `K[]` として返す（`ReadonlyMap<K, V>` でも提供） |
| `.values()` | `public values(): V[]`                  | 登録されている全値を新しい配列 `V[]` として返す（`ReadonlyMap<K, V>` でも提供） |
| `.clear()`  | `public clear(): void`                  | 全要素を削除する                                   |

---

## 7. コアインターフェース (`Disposable`)

決定論的リソース解放構文 `using` 宣言の型適合検査に必須となる構造的インターフェース（[`design.md`](design.md) 4.1, 5.4、[`design_ffi.md`](design_ffi.md) 5）。

```typescript
interface Disposable {
    dispose(): void
}
```

* `using x = expr` において、`expr` の型は `Disposable`（`dispose(): void` メソッドを持つこと）を満たす必要がある。

---

## 8. 非同期・並行プリミティブ (`Promise<T>`, `Channel<T>`, `spawn`)

`async` / `await` コルーチンおよびマルチコア並列実行（[`design.md`](design.md) 4.3, 5.11）の意味解析で参照されるコア型・関数。

### 8.1 `class Promise<T>`

| 役割                 | 意味解析 (`incolith_sema`) での扱い                                                                                 |
| :------------------- | :---------------------------------------------------------------------------------------------------------------- |
| `async` 関数の戻り値 | `async function f(): Promise<T>` の本体内の `return expr` は `T` 型（`Promise<void>` なら値なし）として検査される |
| `await expr` 式      | `expr` の型が `Promise<T>` であることを検査し、式全体の型を `T` として導出する（`async` コンテキスト内のみ許可）  |

### 8.2 `class Channel<T>`

スレッドセーフ（例外的にアトミック参照カウント管理）な所有権ムーブ通信チャネル。

| メンバ        | シグネチャ                        | 説明                                                  |
| :------------ | :-------------------------------- | :---------------------------------------------------- |
| `constructor` | `public constructor()`            | 新しいチャネルを作成する                              |
| `.send()`     | `public send(value: T): void`     | 値の所有権をチャネルへ送信（ムーブ）する              |
| `.recv()`     | `public async recv(): Promise<T>` | チャネルから値を非同期に受信する（`await ch.recv()`） |

### 8.3 `spawn`

| 関数      | シグネチャ                                     | 説明                                                                             |
| :-------- | :--------------------------------------------- | :------------------------------------------------------------------------------- |
| `spawn()` | `function spawn<T>(task: () => T): Promise<T>` | タスクをワーカースレッドプールへ投入し、結果を回収するための `Promise<T>` を返す |

---

## 9. 低レベル・C-FFI コア (`VaList`, `alloc`, `dealloc`)

言語構文やランタイム組み込みと直結する最小限の低レベル定義（[`design.md`](design.md) 4.2、[`design_ffi.md`](design_ffi.md) 3.1）。

### 9.1 `struct VaList`

`export extern "C" function f(n: int, ...args: VaList)` の可変長引数を受け取るコンパイラ組み込み構造体。

| メソッド     | シグネチャ            | 説明                                                                                           |
| :----------- | :-------------------- | :--------------------------------------------------------------------------------------------- |
| `.next<T>()` | `public next<T>(): T` | 次の可変長引数を型 `T`（FFI-Safe 型限定）として取り出す（`unsafe` ブロック内のみ呼び出し可能） |

### 9.2 低レベルヒープ操作

| 関数           | シグネチャ                           | 説明                                                                   |
| :------------- | :----------------------------------- | :--------------------------------------------------------------------- |
| `alloc<T>()`   | `function alloc<T>(): *T`            | 型 `T` 用の生ヒープ領域を確保して可変生ポインタを返す（`unsafe` 必須） |
| `dealloc<T>()` | `function dealloc<T>(ptr: *T): void` | `alloc` で確保した領域を解放する（`unsafe` 必須）                      |

> [!NOTE]
> C-FFI 用の詳細ユーティリティ（`FFI.intoRaw`, `FFI.borrowRaw<T>`, `FFI.fromRaw<T>`, `c_char`, `c_int`, `c_long`, `c_ulong`）は [`design_ffi.md`](design_ffi.md) に従い `incolith:ffi`（明示インポート）に配置し、自動 Prelude (`incolith_core`) には含めない。

---

## 10. 組み込みグローバルオブジェクト & 関数 (`console`, `panic`)

初期ブートストラップ、診断・デバッグ出力、回復不能エラー処理に必須の最小シンボル群（[`design.md`](design.md) 5、[`design_type_inference.md`](design_type_inference.md) 4.2, 7.2、[`design_ffi.md`](design_ffi.md) 2.5, 3.5）。

### 10.1 標準出力オブジェクト `console`

| メソッド          | シグネチャ                           | 説明                                                                       |
| :---------------- | :----------------------------------- | :------------------------------------------------------------------------- |
| `console.write()` | `public write(value: Object): void`      | `value` の文字列表現を標準出力へ改行なしで書き出す                         |
| `console.log()`   | `public log(...args: Object[]): void`    | `args` の文字列表現を標準出力へ改行付きで書き出す（引数省略時は空行出力） |

### 10.2 グローバル関数 `panic`

| 関数      | シグネチャ                               | 説明                                                                                                                             |
| :-------- | :--------------------------------------- | :------------------------------------------------------------------------------------------------------------------------------- |
| `panic()` | `function panic(message: string): never` | エラーメッセージとスタックトレースを標準エラー出力へ出力し、プロセスを即時停止する。戻り値型は `never`（到達不能パスとして扱う） |

---

## 11. `incolith_sema` への導入優先度 (Bootstrap Tiers)

意味解析（`compiler/incolith_sema`）を段階的に立ち上げる際の組み込み登録順は以下の通りとする。

| Tier                           | 対象シンボル                                                                                                                                                                                    | 依存する意味解析機能                                                                                          |
| :----------------------------- | :---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | :------------------------------------------------------------------------------------------------------------ |
| **Tier 1 (最優先・初期MVP)**   | `Object`, プリミティブ派生メンバ, `string`, `Option<T>` (`Some`/`None`), `Result<T, E>` (`Ok`/`Err`), `Array<T>` (`T[]`), `T[N]`, `Map<K, V>`, `Disposable`, `console` (`write`, `log`), `panic` | 基本型検査、双方向局所型推論、テンプレート文字列脱糖、`?.` / `??` / `!` / `try`、`using`、`switch` 網羅性検査 |
| **Tier 2 (FFI・低レベル段階)** | `CString`, `VaList`, `alloc`, `dealloc`                                                                                                                                                  | `extern "C"` FFI-Safe 型検査、`unsafe` 検査、一時 `CString.asPtr()` 寿命チェック                              |
| **Tier 3 (並行・非同期段階)**  | `Promise<T>`, `Channel<T>`, `spawn`                                                                                                                                                      | `async` / `await` 型検査、スレッド間所有権ムーブ検査                                                          |
