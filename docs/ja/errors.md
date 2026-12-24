# Incolith言語 コンパイラーエラー・警告一覧

本ドキュメントは、Incolith コンパイラ（Stage 0）の現行実装で定義されている診断コード（エラー・警告）、出力メッセージ、および日本語での意味をまとめたリファレンスです。

- コンパイラの診断メッセージ本体は **英語** で出力されます。
- 表内の `<...>` は実行時に具体的な識別子・型名・トークン・値などへ置換されるプレースホルダです。
- **ステータス** は、現行ソースコード上で実際に発行（emit）処理が存在するかを示します。
  - **発行中**: コンパイラ内の解析・生成パスから実際に生成されるコード
  - **予約（未発行）**: enum バリアントとして定義済みだが、現行実装ではまだ発行箇所がないコード

> 正本ソース:
> - 診断共通型: [`compiler/incolith_diag/src/diagnostic.rs`](../../compiler/incolith_diag/src/diagnostic.rs)
> - 字句解析: [`compiler/incolith_lexer/src/error.rs`](../../compiler/incolith_lexer/src/error.rs), [`compiler/incolith_lexer/src/lib.rs`](../../compiler/incolith_lexer/src/lib.rs)
> - 構文解析: [`compiler/incolith_parse/src/error.rs`](../../compiler/incolith_parse/src/error.rs)
> - 意味解析: [`compiler/incolith_sema/src/diagnostic.rs`](../../compiler/incolith_sema/src/diagnostic.rs)
> - コード生成: [`compiler/incolith_codegen_llvm/src/error.rs`](../../compiler/incolith_codegen_llvm/src/error.rs)

---

## 診断コード体系の概要

```mermaid
flowchart LR
    L["incolith_lexer<br>(E00xx)"] --> P["incolith_parse<br>(E01xx)"]
    P --> S["incolith_sema<br>(E1xxx-E5xxx / W1xxx)"]
    S --> C["incolith_codegen_llvm<br>(E6xxx)"]
```

| コード帯    | 担当クレート          | 分類                                     |
| :---------- | :-------------------- | :--------------------------------------- |
| **`E00xx`** | `incolith_lexer`        | 字句解析エラー                           |
| **`E01xx`** | `incolith_parse`        | 構文解析エラー                           |
| **`E1xxx`** | `incolith_sema`         | 名前・スコープ解決エラー                 |
| **`E2xxx`** | `incolith_sema`         | 型解決・型推論・サブタイピングエラー     |
| **`E3xxx`** | `incolith_sema`         | 制御フロー・可変性・安全性エラー         |
| **`E4xxx`** | `incolith_sema`         | C-FFI・`unsafe` 制約エラー（予約）       |
| **`E5xxx`** | `incolith_sema`         | モジュールシステム・コンパイラ上限エラー |
| **`E6xxx`** | `incolith_codegen_llvm` | LLVM IR コード生成・検証・JIT 実行エラー |
| **`W1xxx`** | `incolith_sema`         | 意味解析の警告                           |

### 診断レベル（`Severity`）

LSP の `DiagnosticSeverity`（1〜4）に対応しています。

| レベル    | ターミナル表示 | LSP コード | 意味                                     |
| :-------- | :------------- | :--------: | :--------------------------------------- |
| `Error`   | `error`        |    `1`     | コンパイルを停止・失敗させるエラー       |
| `Warning` | `warning`      |    `2`     | コンパイルは継続できるが注意が必要な問題 |
| `Info`    | `info`         |    `3`     | 補足情報・注釈                           |
| `Hint`    | `hint`         |    `4`     | 改善提案・修正ヒント                     |

---

## E00xx: 字句解析エラー（`incolith_lexer`）

すべての字句解析エラーには統一コード **`E0001`**（定数 `LEX_ERROR_CODE`）が割り当てられ、診断メッセージは `Lexical error: <message>` の形式で出力されます。

| コード  | 識別子           | ステータス | メッセージ                 | 日本語の意味                                                                                    |
| :------ | :--------------- | :--------- | :------------------------- | :---------------------------------------------------------------------------------------------- |
| `E0001` | `LEX_ERROR_CODE` | 発行中     | `Lexical error: <message>` | トークン化（字句解析）に失敗したことを示す統一エラー。詳細は下表の `<message>` に出力されます。 |

### `E0001` の個別メッセージ一覧

| カテゴリ           | メッセージ                                                                              | 日本語の意味                                                                                    |
| :----------------- | :-------------------------------------------------------------------------------------- | :---------------------------------------------------------------------------------------------- |
| 不正トークン       | `Invalid token: <c>`                                                                    | 言語で認識できない文字 `<c>` が出現しました。                                                   |
| 不正トークン       | `Invalid token: ..`                                                                     | `..` は有効な演算子ではありません（スプレッド／可変長は `...`、メンバアクセスは `.`）。         |
| `#` 記号           | `Invalid token following '#': expected '[' or identifier, found '<c>'`                  | `#` の直後に `[`（属性 `#[...]`）または識別子（プライベート識別子 `#name`）以外が出現しました。 |
| `#` 記号           | `Unexpected EOF following '#'`                                                          | `#` の直後でファイル終端（EOF）に到達しました。                                                 |
| Bidi 制御文字      | `Unicode bidirectional control character U+<XXXX> is not allowed in comments`           | コメント内に双方向制御文字（Trojan Source 対策で禁止）が含まれています。                        |
| Bidi 制御文字      | `Unicode bidirectional control character U+<XXXX> is not allowed in string literals`    | 文字列リテラル内に双方向制御文字が含まれています。                                              |
| Bidi 制御文字      | `Unicode bidirectional control character U+<XXXX> is not allowed in character literals` | 文字リテラル内に双方向制御文字が含まれています。                                                |
| Bidi 制御文字      | `Unicode bidirectional control character U+<XXXX> is not allowed in template literals`  | テンプレートリテラル内に双方向制御文字が含まれています。                                        |
| コメント           | `Unterminated multi-line comment`                                                       | 複数行コメント `/* ... */` が閉じられていません。                                               |
| 文字列・C 文字列   | `Unterminated string literal: newline in string`                                        | 文字列リテラルが閉じられる前に改行が出現しました。                                              |
| 文字列・C 文字列   | `Unterminated string literal: unexpected EOF`                                           | 文字列リテラルが閉じられる前に EOF に到達しました。                                             |
| C 文字列           | `Null byte is not allowed inside C-string literal`                                      | C 文字列リテラル `c"..."` の内部に NUL バイト（`\0` または実バイト `0x00`）が含まれています。   |
| 文字リテラル       | `Empty character literal`                                                               | 空の文字リテラル `''` です。                                                                    |
| 文字リテラル       | `Unterminated character literal: newline in character literal`                          | 文字リテラルが閉じられる前に改行が出現しました。                                                |
| 文字リテラル       | `Unterminated character literal: unexpected EOF`                                        | 文字リテラルが閉じられる前に EOF に到達しました。                                               |
| 文字リテラル       | `Multi-character or unclosed character literal`                                         | 文字リテラルに 2 文字以上含まれているか、閉じ `'` が欠けています。                              |
| テンプレート文字列 | `Unterminated template interpolation: unclosed '${'`                                    | テンプレート補間 `${` が閉じられる前に EOF に到達しました。                                     |
| テンプレート文字列 | `Unterminated template string literal: newline in template literal`                     | テンプレートリテラルが閉じられる前に改行が出現しました。                                        |
| テンプレート文字列 | `Unterminated template string literal: unexpected EOF`                                  | テンプレートリテラルが閉じられる前に EOF に到達しました。                                       |
| テンプレート文字列 | `Template string interpolation nesting depth exceeded maximum limit`                    | テンプレート補間 `${...}` のネストが既定上限（`MAX_TEMPLATE_NESTING = 64`）を超えました。       |
| エスケープ         | `Invalid escape sequence: '\<c>'`                                                       | サポートされていないエスケープシーケンスです。                                                  |
| エスケープ         | `Unexpected EOF in escape sequence`                                                     | `\` の直後で EOF に到達しました。                                                               |
| Unicode エスケープ | `Unicode escape sequence must have at most 6 hex digits`                                | `\u{...}` 形式の 16 進桁数が 7 桁以上あります。                                                 |
| Unicode エスケープ | `Empty Unicode escape sequence`                                                         | `\u{}` のように 16 進桁が空です。                                                               |
| Unicode エスケープ | `Invalid Unicode scalar value in escape sequence: U+<X>` / `U+<XXXX>`                   | サロゲートや上限超過など、有効な Unicode スカラー値ではありません。                             |
| Unicode エスケープ | `Invalid character in Unicode escape: '<ch>'`                                           | `\u{...}` 内に 16 進数・`}` 以外の文字が含まれています。                                        |
| Unicode エスケープ | `Invalid hex digit in Unicode escape: '<ch>'`                                           | `\uXXXX` 内に 16 進数以外の文字が含まれています。                                               |
| Unicode エスケープ | `Unterminated Unicode escape sequence`                                                  | `\u{...}` が `}` で閉じられていません。                                                         |
| Unicode エスケープ | `Unexpected EOF in Unicode escape sequence`                                             | `\uXXXX` の途中で EOF に到達しました。                                                          |
| 数値リテラル       | `Trailing or consecutive underscores in numeric literal`                                | 数値リテラル内の `_` が末尾または連続しています（例: `1_`, `1__0`）。                           |
| 数値リテラル       | `Exponent part must have at least one digit`                                            | 浮動小数点リテラルの指数部（`e` / `E`）に数字がありません。                                     |
| 数値リテラル       | `Radix prefix '0<prefix>' must be followed by at least one valid digit`                 | `0x` / `0b` / `0o` の直後に有効な桁がありません。                                               |
| 数値リテラル       | `Invalid character '<ch>' following numeric literal`                                    | 数値リテラルの直後に識別子文字・`_`・不正な数字が続いています（例: `123foo`）。                 |
| 数値リテラル       | `Invalid leading zero in decimal integer literal. Octal literals use '0o' prefix`       | 10 進整数に先頭ゼロがあります（8 進数は `0o` 接頭辞を使用）。                                   |

---

## E01xx: 構文解析エラー（`incolith_parse`）

`ParseErrorKind` に対応するエラーコードです。字句エラーがパーサー経由で報告された場合は `E0001` を引き継ぎます。

| コード  | 識別子（`ParseErrorKind`） | ステータス | メッセージ                                               | 日本語の意味                                                                                                                                                                                           |
| :------ | :------------------------- | :--------- | :------------------------------------------------------- | :----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `E0101` | `UnexpectedToken`          | 発行中     | `Expected <expected>, found <found>`                     | 文法上期待されるトークン `<expected>` とは異なるトークン `<found>` が出現しました。                                                                                                                    |
| `E0102` | `UnexpectedEof`            | 発行中     | `Unexpected end of file: expected <expected>`            | `<expected>` を期待している途中でファイル終端（EOF）に到達しました。                                                                                                                                   |
| `E0103` | `ExpectedEos`              | 発行中     | `Expected ';' or newline after statement, found <found>` | 文の終端（`;` または改行）がありません。同一行で複数文を書く場合は `;` で区切るか改行する必要があります。<br>ヒント: `Separate statements on the same line with ';', or place them on separate lines.` |
| `E0104` | `InvalidLiteral`           | 発行中     | リテラル種別ごとのメッセージ（下表参照）                 | リテラルトークンを AST の有効な値へデコードできませんでした。                                                                                                                                          |
| `E0105` | `InvalidAssignmentTarget`  | 発行中     | `Invalid left-hand side in <context>`                    | 代入式・更新式などの左辺に、代入可能ではない式が指定されています。                                                                                                                                     |
| `E0106` | `MissingInitializer`       | 発行中     | `'const' declarations must be initialized`               | `const` 宣言に必須の初期化子（`= <expr>`）がありません。<br>ヒント: `Provide an initializer with '= <expr>' or use 'let'.`                                                                             |
| `E0107` | `RecursionLimitExceeded`   | 発行中     | `Maximum syntax recursion depth (<max_depth>) exceeded`  | 構文のネスト深さがパーサーの上限（既定: `MAX_RECURSION_DEPTH = 128`）を超過しました。                                                                                                                  |
| `E0108` | `SyntaxError`              | 発行中     | 文脈別のメッセージ（下表参照）                           | 上記の専用カテゴリに当てはまらない文脈依存の構文エラーです。                                                                                                                                           |

### `E0104`（`InvalidLiteral`）の主なメッセージ

| メッセージ                                                                             | 日本語の意味                                                                                                                 |
| :------------------------------------------------------------------------------------- | :--------------------------------------------------------------------------------------------------------------------------- |
| `Null byte is not allowed inside C-string literal`                                     | C 文字列リテラル内に NUL バイトが含まれています。                                                                            |
| `Unterminated '${...}' in template literal`                                            | テンプレート補間 `${...}` が閉じられていません。                                                                             |
| `Invalid integer literal '<raw>': <err>`                                               | 整数リテラルのパース失敗（範囲超過など）。<br>ヒント: `Use the 'n' suffix (e.g. 99999999999999999999n) for BigInt literals.` |
| `Invalid float literal '<raw>': <err>`                                                 | 浮動小数点リテラルのパースに失敗しました。                                                                                   |
| `Invalid float literal '<raw>': value overflows 64-bit floating-point range`           | 浮動小数点リテラルが 64-bit `double` の表現範囲を超えました。                                                                |
| `Malformed literal '<raw>'`                                                            | リテラルの区切り文字が不正です。                                                                                             |
| `Empty character literal`                                                              | 空の文字リテラルです。                                                                                                       |
| `Character literal must contain exactly one character`                                 | 文字リテラルはちょうど 1 文字である必要があります。                                                                          |
| `Unexpected end of literal in escape sequence`                                         | エスケープシーケンスの途中でリテラルが終了しています。                                                                       |
| `Invalid escape sequence '\<c>'`                                                       | 無効なエスケープシーケンスです。                                                                                             |
| `Unexpected end of literal in unicode escape`                                          | Unicode エスケープの途中でリテラルが終了しています。                                                                         |
| `Unterminated '\u{...}' escape sequence`                                               | `\u{...}` が閉じられていません。                                                                                             |
| `Invalid '\u{...}' escape sequence`                                                    | `\u{...}` 形式の Unicode エスケープが不正です。                                                                              |
| `Unicode escape '\u{<hex>}' must contain 1 to 6 hex digits`                            | `\u{...}` の桁数が 1〜6 桁の範囲外です。                                                                                     |
| `Invalid unicode escape '\u{<hex>}': <err>`                                            | `\u{...}` の 16 進解析に失敗しました。                                                                                       |
| `Expected 4 hex digits after '\u'`                                                     | `\uXXXX` 形式で 4 桁の 16 進数がありません。                                                                                 |
| `Invalid 4-digit unicode escape '\u<hex>'` / `Invalid unicode escape '\u<hex>': <err>` | `\uXXXX` 形式の 16 進解析に失敗しました。                                                                                    |
| `Invalid Unicode scalar value U+<X>`                                                   | 有効な Unicode スカラー値ではありません。                                                                                    |

### `E0108`（`SyntaxError`）の主なメッセージ

| メッセージ                                                          | 日本語の意味                                                                                                     |
| :------------------------------------------------------------------ | :--------------------------------------------------------------------------------------------------------------- |
| `Rest parameter must be last in function type parameter list`       | 関数型の引数リストでは、残余引数（`...`）は末尾に置く必要があります。                                            |
| `Template interpolation '${}' cannot be empty`                      | テンプレート補間 `${}` の中身が空です。                                                                          |
| `AST node ID space exhausted`                                       | AST ノード ID の採番空間が枯渇しました。                                                                         |
| `Attributes cannot be attached to variable declarations`            | 変数宣言に属性（`#[...]`）を付与できません。                                                                     |
| `Attributes cannot be attached to 'using' declarations`             | `using` 宣言に属性を付与できません。                                                                             |
| `Attributes cannot be attached to interface declarations`           | `interface` 宣言に属性を付与できません。                                                                         |
| `Attributes cannot be attached to 'export default'`                 | `export default` に属性を付与できません。                                                                        |
| `Attributes cannot be attached to named export clauses`             | 名前付き `export { ... }` 節に属性を付与できません。                                                             |
| `Attributes should appear before 'export'`                          | 属性は `export` キーワードの前に記述する必要があります。<br>ヒント: `Move '#[...]' before the 'export' keyword.` |
| `Structs cannot inherit from another struct or class via 'extends'` | `struct` は `extends` で継承できません。<br>ヒント: `Use composition or 'implements <Interface>' instead.`       |

---

## E1xxx: 名前・スコープ解決エラー（`incolith_sema`）

`SemaErrorCode` の名前解決・宣言検証カテゴリです。

| コード  | 識別子（`SemaErrorCode`） | ステータス | メッセージ（代表形式）                                                                                                                                                                   | 日本語の意味                                                                                                                       |
| :------ | :------------------------ | :--------- | :--------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | :--------------------------------------------------------------------------------------------------------------------------------- |
| `E1001` | `UndefinedSymbol`         | 発行中     | `` Cannot find symbol `<name>` in this scope ``                                                                                                                                          | 現在のスコープ内で変数・関数などのシンボル `<name>` が見つかりません。                                                             |
| `E1002` | `UndefinedType`           | 発行中     | `` Cannot find type `<name>` in this scope ``                                                                                                                                            | 現在のスコープ内で型 `<name>` が見つかりません。                                                                                   |
| `E1003` | `DuplicateDefinition`     | 発行中     | `` Duplicate definition of `<name>` ``                                                                                                                                                   | 同一スコープ内でシンボル `<name>` が重複定義されています（可能であれば前回定義位置も副ラベル表示）。                               |
| `E1004` | `DuplicateMember`         | 発行中     | `` Duplicate member `<member_name>` in `<owner_name>` ``                                                                                                                                 | 型・`enum`・オブジェクトリテラル内でメンバ `<member_name>` が重複宣言されています（可能であれば前回定義位置も副ラベル表示）。      |
| `E1005` | `InaccessibleMember`      | 発行中     | `` Member `<member_name>` of `<owner_name>` is <vis> and not accessible here ``                                                                                                          | 可視性制約（`private` / `protected` 等）により、現在の場所からメンバにアクセスできません。                                         |
| `E1006` | `UndefinedMember`         | 発行中     | `` Property or method `<member_name>` does not exist on type `<ty_name>` ``                                                                                                              | 型 `<ty_name>` 上に指定されたプロパティ・メソッド `<member_name>` が存在しません。                                                 |
| `E1007` | `InvalidSelfOrSuper`      | 発行中     | 文脈別メッセージ<br>例: `` `this` type can only be used inside a `class`, `struct`, `interface`, or `enum` `` / `` `super(...)` can only be called inside a derived class constructor `` | `this` / `Self` / `super` を使用できない文脈（型定義外、基底クラスのない型、アロー関数内、デフォルト引数内など）で使用しています。 |
| `E1008` | `InvalidDeclaration`      | 発行中     | 文脈別メッセージ                                                                                                                                                                         | 宣言や修飾子の組み合わせが不正です（例: 可視性を狭めるオーバーライド、不正な `enum` 定義、`async` 関数の型述語戻り値など）。       |

---

## E2xxx: 型解決・型推論・サブタイピングエラー（`incolith_sema`）

`SemaErrorCode` の型検査・双方向型推論・ジェネリクス・インターフェース適合性カテゴリです。

| コード  | 識別子（`SemaErrorCode`）    | ステータス     | メッセージ（代表形式）                                                                                                                                                                | 日本語の意味                                                                                                                                                                           |
| :------ | :--------------------------- | :------------- | :------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ | :------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `E2001` | `TypeMismatch`               | 発行中         | `` Type mismatch: expected `<expected>`, found `<found>` ``                                                                                                                           | 期待される型 `<expected>` と実際の型 `<found>` が一致しません。                                                                                                                        |
| `E2002` | `CyclicTypeAlias`            | 発行中         | `Cyclic type alias detected: <cycle_desc>`                                                                                                                                            | 型エイリアスが循環参照しています。<br>ヒント: `` Use a nominal `class`, `struct`, `interface`, or `enum` for recursive types. ``                                                       |
| `E2003` | `CyclicInheritance`          | 発行中         | `Cyclic inheritance detected: <cycle_desc>`                                                                                                                                           | クラスまたはインターフェースの継承関係が循環しています。                                                                                                                               |
| `E2004` | `RecursiveValueType`         | 発行中         | `` Recursive value type `<type_name>` has infinite size: <detail> ``                                                                                                                  | `struct` 等の値型が自身を直接インライン包含しており、サイズが無限になります。<br>ヒント: `` Break the cycle with a `class`, raw pointer (`*T`), dynamic array (`T[]`), or `Box<T>`. `` |
| `E2005` | `InvalidCastOrOperator`      | 発行中         | 文脈別メッセージ                                                                                                                                                                      | 演算子・キャスト・`new Promise<T>()`・`await` 対象・分割代入対象などの型または使い方が不正です。                                                                                       |
| `E2006` | `ArgumentCountMismatch`      | 発行中         | 文脈別メッセージ<br>例: `Expected at most <max> argument(s), got <n>`                                                                                                                 | 関数・コンストラクタ・パターン等の引数の数が一致しません。                                                                                                                             |
| `E2007` | `MissingTypeAnnotation`      | 発行中         | `Missing type annotation for <subject>`                                                                                                                                               | 推論できない箇所で必須の型注釈が省略されています。                                                                                                                                     |
| `E2008` | `CannotInferWithoutContext`  | 発行中         | 文脈別メッセージ<br>例: `Cannot infer type without an initializer or explicit type annotation` / `` Cannot infer element type for empty array literal `[]` without type annotation `` | 初期化子・文脈型・型注釈が不足しているため（空配列 `[]`、`null` の単独利用、循環初期化など）、型を推論できません。                                                                     |
| `E2009` | `GenericArgumentError`       | 発行中         | 文脈別メッセージ                                                                                                                                                                      | ジェネリック型引数の個数不一致、型制約違反、推論失敗などのエラーです。                                                                                                                 |
| `E2010` | `InterfaceConformanceError`  | 発行中         | 文脈別メッセージ                                                                                                                                                                      | 型がインターフェースの契約を満たしていない、または `Self` 参照・ジェネリックメソッド等によりオブジェクト安全性（動的ディスパッチ）を満たさないエラーです。                             |
| `E2011` | `IntegerLiteralOutOfRange`   | 発行中         | `` Integer literal `<val>` is out of range for `<ty_name>` (<min>..=<max>) ``                                                                                                         | 整数リテラル `<val>` が対象型 `<ty_name>` の表現範囲外です。                                                                                                                           |
| `E2012` | `InvalidFixedArraySize`      | 発行中         | 文脈別メッセージ<br>例: `Fixed-length array size must be at least 1`                                                                                                                  | 固定長配列 `T[N]` の要素数が 1 未満、またはコンパイル時定数として評価できないなど不正です。                                                                                            |
| `E2013` | `InvalidObjectOrDictLiteral` | 予約（未発行） | —                                                                                                                                                                                     | オブジェクトリテラル（匿名構造体）とディクショナリリテラルの解釈エラー用に予約されています。                                                                                           |

---

## E3xxx: 制御フロー・可変性・安全性エラー（`incolith_sema`）

`SemaErrorCode` のデータフロー解析・借用・並行安全性カテゴリです。

| コード  | 識別子（`SemaErrorCode`）   | ステータス | メッセージ（代表形式）                                                                                                                                                                                                                                                                                          | 日本語の意味                                                                                                                                                                                                       |
| :------ | :-------------------------- | :--------- | :-------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | :----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `E3001` | `UseBeforeAssignment`       | 発行中     | `` Variable `<name>` is used before being definitely assigned ``                                                                                                                                                                                                                                                | 確実に値が代入される前に変数 `<name>` を参照・クロージャキャプチャしています（デフォルト引数での自身／後続引数参照も含む）。                                                                                       |
| `E3002` | `ImmutableMutation`         | 発行中     | 文脈別メッセージ<br>例: `` Cannot delete entries through an immutable `&const` reference ``                                                                                                                                                                                                                     | `const` 変数、`readonly` フィールド、`&const T`、`ReadonlyMap` など不変な対象への書き込み・変更・`delete` です。                                                                                                   |
| `E3003` | `MutatingMethodOnConst`     | 発行中     | `` Cannot call mutating method `<method>` on <reason> `` / `` Cannot call mutating method `<method>` on a temporary value; bind it to a `let` variable first ``                                                                                                                                                 | `const` / `using` / `&const T` / `*const T` / `readonly` フィールドや一時値（rvalue）に対して、`struct`・匿名構造体の変更メソッドを呼び出しています。                                                              |
| `E3004` | `NonExhaustiveSwitch`       | 発行中     | `` Non-exhaustive `switch` <kind>: missing pattern `<witness>` ``                                                                                                                                                                                                                                               | `switch` 文・式が網羅的でなく、`<witness>` に一致するパターンが漏れています（`when` ガード付きアームは網羅性に含めません）。                                                                                       |
| `E3005` | `MissingReturn`             | 発行中     | `` Function `<name>` does not return a value of type `<ty>` on all control-flow paths ``                                                                                                                                                                                                                        | `void` / `never` 以外の戻り値型を持つ関数で、`return` しない制御パスが存在します。                                                                                                                                 |
| `E3006` | `InvalidControlFlowContext` | 発行中     | 文脈別メッセージ<br>例: `` `break` statement can only be used inside a loop or labeled statement `` / `` Duplicate label `<label>` in enclosing scope `` / `` Cannot `break` out of a `defer` statement ``                                                                                                      | `break` / `continue` / `return` / `await` / ラベル等の制御フロー構文を許可されない文脈で使用している、またはラベルが重複・未定義です。                                                                             |
| `E3007` | `ReferenceEscape`           | 発行中     | `` Second-class borrow type `<ty>` cannot be used in <context> `` / `` Second-class borrow type inside `<ty>` cannot be embedded in <context> `` / `` Closure cannot capture second-class borrow `<name>` of type `<ty>` ``                                                                                     | 参照（`&T`, `&const T`）やビュー（`Span<T>`, `ReadonlySpan<T>`）などの Second-class 借用型が、戻り値・フィールド・クロージャキャプチャ・`async` 引数・複合型への埋め込み等を通じて許可スコープ外へ脱出しています。 |
| `E3008` | `BorrowConflict`            | 発行中     | `` Cannot access `<name>` while <kind> borrow `<borrow>` is still active `` など                                                                                                                                                                                                                                | 同一呼び出し内の重複借用や、有効なローカル借用と競合するアクセス（少なくとも一方が可変借用）が検出されました。                                                                                                     |
| `E3009` | `NotSendable`               | 発行中     | 例: `` Channel element type `<ty>` is not `Sendable` `` / `` Return type `<ty>` of `spawn` task is not `Sendable` `` / `` Cannot capture non-`Sendable` variable `<name>` of type `<ty>` in `spawn` `` / `` Cannot capture mutable variable `<name>` that is reassigned or mutated across a `spawn` boundary `` | `Channel<T>` の要素型や `spawn` 境界を跨ぐキャプチャ・戻り値・`this`・直接指定されない関数参照などが、静的 `Sendable` 制約を満たしていません。                                                                     |

---

## E4xxx: C-FFI・`unsafe` 制約エラー（`incolith_sema`）

現行実装ではコード定義のみ存在し、未発行です。

| コード  | 識別子（`SemaErrorCode`）  | ステータス     | メッセージ | 日本語の意味                                                                                                 |
| :------ | :------------------------- | :------------- | :--------- | :----------------------------------------------------------------------------------------------------------- |
| `E4001` | `UnsafeRequired`           | 予約（未発行） | —          | `unsafe` ブロック外で危険な操作（生ポインタ参照外し、`extern "C"` 呼び出し等）を行った場合のエラー用に予約。 |
| `E4002` | `NotFfiSafe`               | 予約（未発行） | —          | `extern "C"` 境界で使用できない非 FFI-Safe 型に対するエラー用に予約。                                        |
| `E4003` | `ClosureInFfiCallback`     | 予約（未発行） | —          | 環境をキャプチャするクロージャを C コールバック関数ポインタへ渡した場合のエラー用に予約。                    |
| `E4004` | `InvalidExternOrAttribute` | 予約（未発行） | —          | 不正な `extern` 宣言や属性（`#[...]`）に対するエラー用に予約。                                               |
| `E4005` | `CStringSafetyViolation`   | 予約（未発行） | —          | C 文字列（`*const char` / `c"..."`）の安全性違反に対するエラー用に予約。                                     |

---

## E5xxx: モジュールシステム・コンパイラ上限エラー（`incolith_sema`）

| コード  | 識別子（`SemaErrorCode`） | ステータス     | メッセージ（代表形式）                                        | 日本語の意味                                                                                                                                   |
| :------ | :------------------------ | :------------- | :------------------------------------------------------------ | :--------------------------------------------------------------------------------------------------------------------------------------------- |
| `E5001` | `ModuleNotFound`          | 予約（未発行） | —                                                             | インポート対象のモジュールが見つからない場合のエラー用に予約。                                                                                 |
| `E5002` | `CyclicModuleDependency`  | 予約（未発行） | —                                                             | モジュール間の循環依存に対するエラー用に予約。                                                                                                 |
| `E5003` | `UnresolvedImportExport`  | 発行中         | `` Cannot find exported symbol `<name>` in this module ``     | モジュール内で指定された `export` / `import` 対象シンボルが見つかりません。                                                                    |
| `E5004` | `LimitExceeded`           | 発行中         | `Maximum recursion depth (<max>) exceeded while <phase>` など | 型解決・`enum` 判別子評価・固定長配列サイズ評価・タプル添字評価などで再帰深さ上限（既定: `DEFAULT_MAX_RECURSION_DEPTH = 256`）を超過しました。 |

---

## E6xxx: LLVM IR コード生成・JIT 実行エラー（`incolith_codegen_llvm`）

`CodegenErrorCode` に対応するエラーコードです。`Display` 出力は `[E600x] <message>` の形式になります。

| コード  | 識別子（`CodegenErrorCode`） | ステータス | メッセージ（代表形式）                                                                                                                                                                                                                    | 日本語の意味                                                                                                                                |
| :------ | :--------------------------- | :--------- | :---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | :------------------------------------------------------------------------------------------------------------------------------------------ |
| `E6001` | `UnsupportedFeature`         | 発行中     | 機能・型ごとのメッセージ                                                                                                                                                                                                                  | 現行コード生成フェーズの範囲外、または未実装の言語機能・型（例: `class` アロケーション、`for..of`/`for..in`、`interface`、`enum` 等）です。 |
| `E6002` | `SemanticInconsistency`      | 発行中     | 欠落・不整合ごとのメッセージ                                                                                                                                                                                                              | コード生成に必要な意味解析情報（ノードの型・解決先・`SymbolId`・`struct` レイアウト等）が欠落または不整合です。                             |
| `E6003` | `IrGenerationFailed`         | 発行中     | 操作ごとのメッセージ                                                                                                                                                                                                                      | LLVM ビルダー操作・GEP・store・関数本体終端生成など、LLVM IR への lowering 処理に失敗しました。                                             |
| `E6004` | `ModuleVerificationFailed`   | 発行中     | `LLVM module verification failed: <err>`                                                                                                                                                                                                  | 生成された LLVM モジュールの検証（verify）に失敗し、不正な IR が検出されました。                                                            |
| `E6005` | `JitExecutionFailed`         | 発行中     | 例:<br>`cannot JIT-execute <target>-bit target module on a <host>-bit host`<br>`failed to initialize native LLVM target: <err>`<br>`failed to create JIT execution engine: <err>`<br>`` failed to look up JIT symbol `<symbol>`: <err> `` | ネイティブ LLVM ターゲット初期化、ホストとのビット幅不一致、JIT 実行エンジン生成、またはシンボル解決に失敗しました。                        |

---

## W1xxx: 意味解析の警告（`incolith_sema`）

| コード  | 識別子（`SemaErrorCode`） | ステータス     | メッセージ（代表形式）                                                                                                               | 日本語の意味                                                                                                             |
| :------ | :------------------------ | :------------- | :----------------------------------------------------------------------------------------------------------------------------------- | :----------------------------------------------------------------------------------------------------------------------- |
| `W1001` | `UnusedBinding`           | 予約（未発行） | —                                                                                                                                    | 未使用の変数・バインディングに対する警告用に予約。                                                                       |
| `W1002` | `UnreachableCode`         | 発行中         | `Unreachable statement` / `` Unreachable `case` arm in `switch` statement `` / `` Unreachable `default` arm in `switch` statement `` | 実行されることのない文、または先行パターンに吸収されて到達しない `switch` アーム（`case` / `default`）が検出されました。 |

---

## コンパイラの既定制限値

エラーコード（`E0001` / `E0107` / `E5004`）と関連する主な既定上限値です。

| 定数                          | 既定値 | クレート       | 超過時のコード |
| :---------------------------- | :----: | :------------- | :------------- |
| `MAX_TEMPLATE_NESTING`        |  `64`  | `incolith_lexer` | `E0001`        |
| `MAX_RECURSION_DEPTH`         | `128`  | `incolith_parse` | `E0107`        |
| `DEFAULT_MAX_RECURSION_DEPTH` | `256`  | `incolith_sema`  | `E5004`        |