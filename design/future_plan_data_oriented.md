# Incolith 将来機能拡張計画 (Future Plan: DOD / DOP / ゲーム開発・ECS 対応)

## 1. 位置づけと運用方針 (Scope & Policy)

本ドキュメントは、[`design.md`](design.md) を中心とする現行の確定仕様をベースに、将来的な **データ指向設計（DOD: Data-Oriented Design / ゲーム開発・ECS フレームワーク）** および **データ指向プログラミング（DOP: Data-Oriented Programming / 不変データ・ADT・関数パイプライン）** への応用を見据えた機能拡張の検討事項をまとめたものである。

### 基本方針
1. **現行仕様の優先**: 現時点のコンパイラ実装作業は、あくまで既に確定・記載済みの [`design.md`](design.md)・[`design_type_inference.md`](design_type_inference.md)・[`design_ffi.md`](design_ffi.md)・[`design_dictionaries_type.md`](design_dictionaries_type.md) に沿って進める。
2. **矛盾回避と一部機能の先行取り込み検討**: 将来の拡張を追加する際に「既存の構文・型システム・メモリ規則と衝突する」「後から導入すると破壊的変更や大規模な再設計になる」と判明した要素については、**現フェーズでも先行取り込み、または将来の拡張を阻害しない設計余地の確保**を検討する。

```mermaid
flowchart TB
    Core["現行コア仕様 - design.md: struct値型 / &T参照 / enum直和型 / switch / 単相化ジェネリクス / ORC / C-FFI"]

    subgraph DOD["Data-Oriented Design (ゲーム・ECS・高スループット計算)"]
        D1["Safe ゼロコピースライスビュー (Span / ReadonlySpan)"]
        D2["要素へのインプレース参照渡し (&arr[i] / 参照イテレーション)"]
        D3["Arena / Chunk アロケータ抽象化"]
        D4["ECSクエリ向け拡張 (可変長ジェネリクス / 型情報 / SoA支援)"]
        D5["並列走査 & SIMD ベクトル型"]
    end

    subgraph DOP["Data-Oriented Programming (不変データ・ADT・データ変換)"]
        P1["読み取り専用コレクションビュー (readonly T[] / ReadonlyMap)"]
        P2["イミュータブル更新の強化 (配列スプレッド / ネスト更新)"]
        P3["再帰 ADT & Box 透過マッチ"]
        P4["シリアライズ / スキーマ導出"]
    end

    Early["先行検討・矛盾回避ライン: 借用ビューの型規則 / &Tエイリアシング規則 / readonly型修飾子の構文余地 / sizeof・alignof・offsetof"]

    Core --> Early
    Early --> DOD
    Early --> DOP
```

---

## 2. Data-Oriented Design (DOD) & ゲーム開発 / ECS 向け拡張

現行仕様の `struct`（値型・インライン展開・継承禁止）、`#[repr(...)]`（C-ABI レイアウト制御）、`&T` / `&const T`（ゼロコスト参照渡し）、静的単相化ジェネリクス、スレッド局所非アトミック ORC は、すでに DOD / ECS と高い親和性を持つ。ゲーム開発や高性能 ECS フレームワークを自然に構築できるようにするため、以下を将来拡張として検討する。

### 2.1 Safe なゼロコピー連続メモリビュー (`Span<T>` / `ReadonlySpan<T>`) 【優先度: 高 → 確定仕様へ昇格済み】

* **反映状況**: [`design.md`](design.md) §3.2・§3.3・§3.6 および [`design_ffi.md`](design_ffi.md) §3.3 に反映済み（Second-class borrow 規則、明示 `.asSpan()` / `.asReadonlySpan()`、`.sliceView()`、不変型パラメータ）。
* **補足（今後の拡張余地）**: `Span<T>` を保持したまま配列を安全に 2 分割する `.splitAt(mid)` 等のヘルパーや、C# / Rust に近い高水準イテレータ API は標準ライブラリ拡充に合わせて追加を検討する。

### 2.2 配列要素へのインプレース参照渡しと参照イテレーション 【優先度: 高 → 確定仕様へ一部昇格済み】

* **`&expr` の厳格 LValue 規則（確定済み）**:
  * `arr[i]`（`T[]`, `readonly T[]`, `T[N]`, `Span<T>`, `ReadonlySpan<T>`, `*T`）や実体フィールドに対する `&arr[i]` / `&const arr[i]`、および要素型の不変一致規則は [`design.md`](design.md) §3.3 に反映済み（アクセサ・`Map[k]`・`string[i]` への `&` は禁止）。
* **残る将来拡張（参照イテレーション構文）**:
  * 現行の `for (let x of arr)` は値取得（値型 `struct` はコピー）を維持する。将来的に ECS ループの記述量をさらに下げるため、`for (let &pos of positions)` / `for (const &vel of velocities)` のような参照イテレーション糖衣構文の導入を検討する。

### 2.3 `&T` / `&const T` / `Span<T>` のエイリアシング規則 【優先度: 高 → 確定仕様へ昇格済み】

* **反映状況**:
  * Swift 方式の **局所排他制御（Local Exclusivity）** として [`design.md`](design.md) §3.3 に反映済み（同一呼び出し内の重複可変借用禁止、直交フィールド `&s.x`/`&s.y` は許可、ローカル借用中のルート変数変更および `T[]` リサイズ操作禁止）。
  * 静的チェックの実装は `incolith_sema` Phase 5（`flow.rs`）、LLVM `noalias` 最適化ヒント付与は `incolith_codegen_llvm` Phase 7 へ位置づける。

### 2.4 アリーナ／チャンクアロケータの具体化

* **現行仕様とのギャップ**:
  * [`design.md`](design.md) §4.2 で「アリーナアロケータ」「`alloc<T>()` / `dealloc(ptr)`」への言及があるが、具体的な型・API・`using` 連携は未定義。
* **拡張案**:
  * **フレームアリーナ (`FrameArena` / `ScratchArena`)**: `using arena = new FrameArena(bytes)` のように [`design.md`](design.md) §5.4 の `using`（`Disposable`）と組み合わせ、1 フレーム分の計算用一時バッファ・一時配列を O(1) バンプ確保し、スコープ／フレーム終了時に一括解放する標準 API を設計する。
  * **ECS チャンク向け型付き未初期化バッファ**: ORC 管理対象外（POD / FFI-Safe `struct` 専用）の連続メモリブロックを安全に確保・整列（アライメント指定）・破棄できる `RawBuffer<T>` 的な低レベルビルディングブロックを標準ライブラリ（`incolith:mem` 等）へ位置づける。

### 2.5 ECS フレームワーク向け型・メタプログラミング支援

* **目標**: ボイラープレートを抑えつつ、型安全でゼロコストな `World` / `Query` / `SoA` を記述できるようにする。
* **段階的検討案**:
  1. **現行機能の活用範囲の検証（追加機能なし）**: 単相化ジェネリクス + `&T` 参照 + `struct` + 構造的 `interface` を用い、まずは `world.each<A, B>(...)` や Sparse Set ベースの ECS がどこまで自然に書けるか検証する。
  2. **レイアウト問い合わせプリミティブ**: [`design_ffi.md`](design_ffi.md) でも登場する `sizeof(T)` に加え、`alignof(T)`、`offsetof(T, field)` をコンパイル時定数式として整備する。
  3. **可変長ジェネリクス / タプル抽象（将来）**: `Query<...Components>` のように任意個数のコンポーネント型を受け取れる可変長型パラメータの是非を検討する。
  4. **コンパイル時型情報 / SoA 変換支援（将来）**: コンポーネント構造体のフィールドをコンパイル時に展開して SoA コンテナ（`SoA<Particle>` 等）を導出できる制限付き `comptime` メタプログラミングまたはマクロ／属性機構の検討。

### 2.6 SIMD ベクトル型と並列イテレーション

* **検討案**:
  * **自動ベクトル化の促進**: `Span<T>` / `T[N]` 上の単純ループに対するコンパイラのループベクトル化支援。
  * **組み込み SIMD 型**: ゲームの数学演算（行列・ベクトル・パーティクル更新）向けに、LLVM ベクトル型へ直接マップされる固定幅 SIMD 値型（`f32x4`, `i32x4` 等）または標準数学ライブラリ `incolith:simd` を将来追加する。
  * **データ並列実行**: [`design.md`](design.md) §5.11 の `spawn()` と連携し、不重複なチャンク単位（`Span<T>` 分割）をワーカースレッド群で安全に並列走査する `parallelForChunks` 的な仕組みを検討する。

```typescript
// Future image: Safe DOD / ECS System loop using Span<T> and in-place references
function moveSystem(positions: Span<Position>, velocities: ReadonlySpan<Velocity>, dt: float) {
    for (let i = 0; i < positions.length; i += 1) {
        integrate(&positions[i], &velocities[i], dt)
    }
}
```

---

## 3. Data-Oriented Programming (DOP) 向け拡張

DOP の中核である「データとロジックの分離」「イミュータブルな値中心のモデリング」「直和型（ADT）とパターンマッチングによる分岐」は、現行仕様でも `enum` + `switch` + 値型 `struct` / 匿名構造体 + `const`（Deep const）+ スプレッド構文でかなり書ける。さらに完成度を高めるための検討事項を以下に挙げる。

### 3.1 参照型コレクションの読み取り専用ビュー (`readonly T[]` / `ReadonlyMap<K, V>`) 【優先度: 高 → 確定仕様へ昇格済み】

* **反映状況**:
  * [`design.md`](design.md) §3.5・§3.6・§3.7、[`design_type_inference.md`](design_type_inference.md)、[`incolith_syntax_grammar.g4`](grammer/incolith_syntax_grammar.g4) へ反映済み（`readonly T[]` = `ReadonlyArray<T>`、`ReadonlyMap<K, V>`、不変型パラメータ、`T[] -> readonly T[]` および `Map<K, V> -> ReadonlyMap<K, V>` 暗黙変換、`prefixType` 優先順位）。
* **補足（今後の拡張余地）**:
  * クラスや匿名構造体全体の深い不変ビュー（TypeScript の `Readonly<T>` 的なマップド型やディープ読み取り専用修飾子）は、DOP のさらなる拡充時に検討する。

### 3.2 イミュータブルデータ変換のエルゴノミクス強化

* **現行仕様**: 匿名構造体（`{ ...base, z: 3 }`）と `struct`（`Struct { ...base, field: v }`）のスプレッド構文がサポート済み。
* **拡張案**:
  * **配列リテラルのスプレッド**: `[...items, newItem]` / `[...head, ...tail]` による新しい `T[]` の簡潔な生成。
  * **残余パターン（Rest Pattern）**: `switch` や分割代入で `[let first, ...let rest]` や `{ id: let id, ...let props }` を扱えるようにする検討。
  * **ネストされた不変データの部分更新**: 深い階層を持つ値型（`struct` / 匿名構造体）の一部フィールドだけを更新したコピーを作る糖衣構文（C# の `with` 式相当など）の検討。

### 3.3 再帰的 ADT (`enum`) と `Box<T>` の扱いやすさ向上

* **現行仕様とのギャップ**:
  * [`design.md`](design.md) §3.4 により、スタックサイズ確定のため `enum` の直接自己再帰は禁止されており、木構造や AST 等では `Box<T>` や `T[]`・`class` を経由する仕様となっている。
* **拡張案**:
  * 標準ライブラリ `Box<T>`（単一所有・ORC 管理のヒープボックス値ラッパー）の具体的な定義とメソッドを確定する。
  * `switch` のパターンマッチングにおいて、`Box<T>` を挟んだ再帰データ（例: AST ノードや構文データ）を冗長なアンラップなしでネスト分解できるマッチ構文（自動逆参照パターン等）を検討する。

### 3.4 データ境界でのシリアライズ / スキーマ変換

* **検討案**:
  * DOP では「外部入力（JSON / バイナリ / 設定ファイル）→ 型付き値データ（`struct` / `enum`）→ 純粋変換 → 出力」のパイプラインが多用される。
  * 将来的にコンパイル時型情報や属性（`#[derive(...)]` 的な仕組み）を導入する際は、ECS のコンポーネント定義・リフレクションと基盤を共有し、JSON やバイナリ（セーブデータ・通信パケット）との相互変換をボイラープレートなしで生成できる設計を目指す。

---

## 4. 現行実装との整合性チェック（先行検討・矛盾回避マトリクス）

「現時点では既存仕様に沿って実装を進めつつ、将来の拡張と矛盾・手戻りが生じる点のみ先行取り込みや設計余地の確保を検討する」ための判断基準を整理する。

| 検討項目 | 現行仕様との関係・矛盾リスク | ステータス | 対応内容 |
| :--- | :--- | :--- | :--- |
| **`readonly T[]` / `ReadonlyMap<K, V>`** | 既に `readonly` キーワードがメンバ修飾子として存在する。型位置への追加はパーサーと `Ty` / `Prelude` 設計に影響する。 | **確定仕様へ反映済み** | [`design.md`](design.md)・`.g4`・[`design_type_inference.md`](design_type_inference.md) に仕様反映。AST・パーサー・Sema 型基盤を先行実装。 |
| **`Span<T>` / `ReadonlySpan<T>`** | `.slice()` がコピー型である一方、Safe なゼロコピービューがなかった。`&T` と同じ Second-class 規則を共有する。 | **確定仕様へ反映済み** | [`design.md`](design.md) §3.2・§3.3・§3.6 に仕様反映。Prelude 登録と `is_second_class_borrow()` の汎用化を先行実装（逃避検査は Phase 5 `flow.rs`）。 |
| **`&expr` LValue 範囲と局所排他制御** | アクセサや `Map[k]` への `&` 許可、および重複可変借用許容を後から禁止すると破壊的変更になる。 | **確定仕様へ反映済み** | [`design.md`](design.md) §3.3 に反映。厳格 LValue・要素型不変一致を先行実装し、局所排他制御・借用中リサイズ禁止を Phase 5 計画へ組込。 |
| **レイアウト定数組み込み (`sizeof`, `alignof`, `offsetof`)** | `sizeof` は [`design_ffi.md`](design_ffi.md) で既出。`alignof` / `offsetof` も定数評価式として追加可能。 | **中（今後検討）** | FFI・コード生成の検証と合わせて、コンパイル時定数式として実装しやすいタイミングでの取り込みを検討する。 |
| **`Box<T>` と再帰 ADT マッチ** | [`design.md`](design.md) §3.4 で存在が前提とされているが、詳細仕様と Prelude 登録が未定義。 | **中（今後検討）** | 通常のジェネリック型として後から追加可能。ただし名前空間（Prelude 組み込み）の衝突がないよう予約名を意識しておく。 |
| **Arena アロケータ / `RawBuffer<T>` / `for (let &x of arr)`** | [`design.md`](design.md) §4.2 の方針に沿う機能および糖衣構文であり、現行仕様と矛盾しない。 | **低（後回し可）** | `using`（`Disposable`）と FFI / 手動メモリ基盤、および Phase 5 借用フロー解析が整った後に順次設計・追加する。 |
| **可変長ジェネリクス・コンパイル時リフレクション・SIMD 型** | 構文・Sema・Codegen の大規模拡張となるが、現行仕様と直接矛盾する要素は少ない。 | **低（将来フェーズ）** | 現行ロードマップ（[`design.md`](design.md) §7）の完了後、実際のゲーム／ECS ユースケースを見ながら段階的に設計する。 |

---

## 5. 次のアクション候補 (Next Steps)

優先度高の 3 項目は確定仕様および `plan_docs/` へ昇格済みのため、以降は中・低優先度項目のうち実装フェーズの進捗に合わせて必要になったものから仕様化する。

1. **`Box<T>` の具体仕様**（再帰的 `enum` および `switch` 透過パターンマッチとの連携）
2. **`alignof(T)` / `offsetof(T, field)`**（FFI・低レベルバッファ向けコンパイル時定数式）
3. **`FrameArena` / `RawBuffer<T>` および `for (let &x of arr)`**（ECS / ゲーム向け高水準エルゴノミクス）
