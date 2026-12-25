// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Comprehensive verification of every positive code sample across the 4 core design docs:
//! `design/design.md`, `design/design_type_inference.md`, `design/design_ffi.md`, and
//! `design/design_corelib.md`. Each passing sample is also verified for strict side-table
//! completeness via `side_table_completeness_test::assert_side_table_complete`.

use std::sync::Arc;

use incolith_diag::SourceMap;
use incolith_parse::parse;
use incolith_sema::{
    analyze, analyze_with_resolver, InMemoryModuleResolver, SemaErrorCode, SemaOutput,
};

use crate::side_table_completeness_test::assert_side_table_complete;

/// Parses, analyzes, asserts zero errors, and verifies strict side-table completeness.
fn assert_sample_ok(name: &str, src: &str) -> SemaOutput {
    let mut sources = SourceMap::new();
    let fid = sources.add_file(name, src);
    let parsed = parse(src);
    assert!(
        !parsed.has_errors(),
        "[{}] unexpected parse errors: {:?}",
        name,
        parsed.to_diagnostics(fid)
    );
    let out = analyze(&parsed.program, fid);
    assert!(
        !out.has_errors(),
        "[{}] unexpected sema errors: {:?}",
        name,
        out.diagnostics()
    );
    assert_side_table_complete(&parsed.program, &out.model, out.model.entry_module_id().unwrap());
    out
}

/// Parses and analyzes a negative sample, asserting at least one diagnostic with `expected_code`.
fn assert_sample_err(name: &str, src: &str, expected_code: SemaErrorCode) {
    let mut sources = SourceMap::new();
    let fid = sources.add_file(name, src);
    let parsed = parse(src);
    assert!(
        !parsed.has_errors(),
        "[{}] unexpected parse errors: {:?}",
        name,
        parsed.to_diagnostics(fid)
    );
    let out = analyze(&parsed.program, fid);
    assert!(
        out.diagnostics()
            .iter()
            .any(|d| d.code == Some(expected_code.as_str())),
        "[{}] expected error `{}`, got: {:?}",
        name,
        expected_code.as_str(),
        out.diagnostics()
    );
}

// ===========================================================================
// 1. design/design.md samples
// ===========================================================================

/// Verifies `design/design.md` Sec 3.1 (hybrid typing: structural interface, struct, class).
#[test]
fn design_md_3_1_hybrid_typing() {
    assert_sample_ok(
        "design_3_1.inh",
        r#"
interface HasPosition {
    x: double;
    y: double;
}

function printPosition(pos: HasPosition) {
    console.log(`Position: (${pos.x}, ${pos.y})`);
}

struct Vector2 {
    x: double;
    y: double;
}
let v = Vector2 { x: 10.0, y: 20.0 };
printPosition(v);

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
"#,
    );
}

/// Verifies `design/design.md` Sec 5.1 (variables, scoping, loops; with minimal `User` stub).
#[test]
fn design_md_5_1_variables_and_syntax() {
    assert_sample_ok(
        "design_5_1.inh",
        r#"
class User {
    readonly id: ulong;
    public name: string;
    constructor(id: ulong, name: string) {
        this.id = id;
        this.name = name;
    }
}

struct Point { x: double; y: double }

let count = 10
count += 5

const MAX_SIZE: int = 100
const origin = Point { x: 0.0, y: 0.0 }

const user = new User(1, "Alice")
user.name = "Bob"

let score = 85
if (score >= 80) {
    let message = "Pass"
    console.log(message)
}

for (let i = 0; i < 5; i += 1) {
    console.log(`Index: ${i}`)
}
"#,
    );
}

/// Verifies `design/design.md` Sec 5.2 (functions, lambdas, closures, higher-order calls).
#[test]
fn design_md_5_2_functions_and_closures() {
    assert_sample_ok(
        "design_5_2.inh",
        r#"
function add(a: int, b: int): int {
    return a + b;
}

let multiply: (a: int, b: int) => int = (a: int, b: int): int => a * b;

function makeCounter(step: int): () => int {
    let count = 0;
    return () => {
        count += step;
        return count;
    };
}

let counter = makeCounter(2);
console.log(`Count: ${counter()}`);
console.log(`Count: ${counter()}`);

function apply(x: int, f: (v: int) => int): int {
    return f(x);
}
let res = apply(10, (v: int) => v * 2);
"#,
    );
}

/// Verifies `design/design.md` Sec 5.3 (class, accessors, inheritance, struct, fixed array; `sqrt` stub).
#[test]
fn design_md_5_3_class_and_struct() {
    assert_sample_ok(
        "design_5_3.inh",
        r#"
function sqrt(x: double): double {
    return x;
}

class User {
    readonly id: ulong;
    public name: string;
    protected role: string;
    private passwordHash: string;
    #internalToken: string;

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
        console.log(`Role: ${this.role}`);
    }
}

struct Vector2 {
    x: double;
    y: double;

    constructor(x: double, y: double) {
        this.x = x;
        this.y = y;
    }

    public length(): double {
        return sqrt(this.x * this.x + this.y * this.y);
    }

    public add(dx: double, dy: double) {
        this.x += dx;
        this.y += dy;
    }
}

let v1 = new Vector2(10.0, 20.0);
v1.add(5.0, 5.0);

const v2 = Vector2 { x: 3.0, y: 4.0 };
console.log(`Length: ${v2.length()}`);

struct Matrix4x4 {
    data: float[16];
}
"#,
    );
}

/// Verifies `design/design.md` Sec 5.4 (extern "C", unsafe defer, using Disposable, refs & raw ptrs).
#[test]
fn design_md_5_4_ffi_defer_using_refs() {
    assert_sample_ok(
        "design_5_4.inh",
        r#"
extern "C" {
    function puts(s: *const ubyte): int
    function malloc(size: size_t): rawptr
    function free(ptr: rawptr)
}

function processBuffer(): Result<void, string> {
    let buf = unsafe { malloc(1024) }
    defer unsafe { free(buf) }
    return Ok(())
}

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
}

function increment(target: &int) {
    *target += 1
}

function printValue(target: &const int) {
    console.log(`Value: ${*target}`)
}

let val: int = 42
const fixedVal: int = 10

increment(&val)
printValue(&val)
printValue(&fixedVal)

let ptr: *int = &val
unsafe {
    *ptr = 100
}
console.log(`Modified: ${val}`)
"#,
    );
}

/// Verifies `design/design.md` Sec 5.5 (multi-file ES Modules `math.inh` + `main.inh`).
#[test]
fn design_md_5_5_modules() {
    let math_src = r#"
export const PI: double = 3.1415926535;

export function add(a: int, b: int): int {
    return a + b;
}

export struct Point {
    x: double;
    y: double;
}

function internalHelper() {}
"#;
    let main_src = r#"
import { PI, add, Point } from "./math";

function main(): int {
    let pt = Point { x: 0.0, y: PI };
    let sum = add(10, 20);
    console.log(`Sum: ${sum}`);
    return 0;
}
"#;
    let mut sources = SourceMap::new();
    let math_fid = sources.add_file("math.inh", math_src);
    let main_fid = sources.add_file("main.inh", main_src);
    let math_parsed = parse(math_src);
    let main_parsed = parse(main_src);
    assert!(!math_parsed.has_errors());
    assert!(!main_parsed.has_errors());

    let math_prog = Arc::new(math_parsed.program);
    let main_prog = Arc::new(main_parsed.program);

    let mut resolver = InMemoryModuleResolver::new();
    resolver.add_module("math.inh", math_fid, Arc::clone(&math_prog));
    resolver.add_module("main.inh", main_fid, Arc::clone(&main_prog));

    let out = analyze_with_resolver("main.inh", Arc::clone(&main_prog), main_fid, &mut resolver);
    assert!(!out.has_errors(), "sema errors: {:?}", out.diagnostics());
    let math_id = out.model.module_by_name("math.inh").unwrap().module_id;
    let main_id = out.model.entry_module_id().unwrap();
    assert_side_table_complete(&math_prog, &out.model, math_id);
    assert_side_table_complete(&main_prog, &out.model, main_id);
}

/// Verifies `design/design.md` Sec 5.6 (ADT enum, numeric enum, Result, try, switch).
#[test]
fn design_md_5_6_enums_and_try() {
    assert_sample_ok(
        "design_5_6.inh",
        r#"
enum WebEvent {
    PageLoad,
    KeyPress(char),
    Click(x: int, y: int),
    Message(string),
}

enum FileError {
    NotFound = 1,
    PermissionDenied = 2,
}

function readFile(path: string): Result<string, FileError> {
    if (path == "") {
        return Err(FileError.NotFound);
    }
    return Ok("file content...");
}

function loadConfig(): Result<string, FileError> {
    let content = try readFile("config.json");
    console.log("Config loaded successfully.");
    return Ok(content);
}

function run() {
    switch (loadConfig()) {
        case Ok(let cfg):
            console.log(`Config: ${cfg}`);
        case Err(let err) when err == FileError.NotFound:
            console.log("Config file not found, using default.");
        case Err(let err):
            console.log("Failed to load config.");
    }

    let safeContent = readFile("test.txt").unwrapOr("default");
}
"#,
    );
}

/// Verifies `design/design.md` Sec 5.7 (pattern-matching switch expression & statement).
#[test]
fn design_md_5_7_pattern_matching() {
    let out = assert_sample_ok(
        "design_5_7.inh",
        r#"
struct ErrInfo {
    isFatal: bool;
    message: string;
}

function getResult(): Result<string, ErrInfo> {
    return Ok("ready");
}

let result = getResult();

let statusMessage = switch (result) {
    case Ok(let data) => `Data: ${data}`,
    case Err(let err) when err.isFatal => "Fatal error!",
    case Err(let err) => `Error: ${err.message}`,
};

struct Point {
    x: int;
    y: int;
}

let pt = Point { x: 0, y: 10 };

switch (pt) {
    case Point { x: 0, y: 0 }:
        console.log("origin");
    case Point { x: 0, y: let y } when y > 0:
        console.log(`posY: ${y}`);
    case Point { x: let x, y: let y }:
        console.log(`pos: (${x}, ${y})`);
    default:
        console.log("other");
}
"#,
    );
    // `default:` after exhaustive struct pattern emits warning `W1002` (not an error).
    assert!(out
        .diagnostics()
        .iter()
        .any(|d| d.code == Some("W1002")));
}

/// Verifies `design/design.md` Sec 5.8 (generics, constraints, `Self`, Pair).
#[test]
fn design_md_5_8_generics() {
    assert_sample_ok(
        "design_5_8.inh",
        r#"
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

interface Comparable {
    compareTo(other: Self): int;
}

function max<T extends Comparable>(a: T, b: T): T {
    return a.compareTo(b) >= 0 ? a : b;
}

struct Pair<T, U> {
    first: T;
    second: U;
}

let numPair = Pair { first: 10, second: 20 };
"#,
    );
}

/// Verifies `design/design.md` Sec 5.9 (dynamic/fixed arrays, slice, reverse inference, string).
#[test]
fn design_md_5_9_arrays_and_slices() {
    assert_sample_ok(
        "design_5_9.inh",
        r#"
let dynamicArr = [1, 2, 3, 4, 5];
dynamicArr.push(6);
console.log(`Dynamic Length: ${dynamicArr.length}`);

let fixedArr: int[5] = [10, 20, 30, 40, 50];
console.log(`Fixed Element: ${fixedArr[0]}`);

function sum(arr: int[]): int {
    let total = 0;
    for (let i = 0; i < arr.length; i += 1) {
        total += arr[i];
    }
    return total;
}

let sub1: int[] = dynamicArr.slice(1, 4);
let sub2: int[] = fixedArr.slice(0, 3);

sum(sub1);
sum(fixedArr.slice(2));

let text = "Hello, Incolith!";
let greeting: string = text.substring(0, 5);
let ch: char = text[0];
"#,
    );
}

/// Verifies `design/design.md` Sec 5.10 (anonymous structs, spread, interface match, Map, delete).
#[test]
fn design_md_5_10_objects_and_dictionaries() {
    assert_sample_ok(
        "design_5_10.inh",
        r#"
let point2D = { x: 10, y: 20 };
let point3D = { ...point2D, z: 30 };
console.log(`Point3D: (${point3D.x}, ${point3D.y}, ${point3D.z})`);

interface ClickListener {
    onClick(x: int, y: int): void;
}

function register(listener: ClickListener) {
    listener.onClick(10, 20);
}

register({
    onClick(x: int, y: int) {
        console.log(`Clicked: (${x}, ${y})`);
    }
});

let config = { "host": "localhost", "port": "8080" };
config.port = "9000";
config["timeout"] = "30";

let host: string = config.host ?? "127.0.0.1";
console.log(`Host: ${host}`);

config["size"] = "large";
console.log(`Map elements: ${config.size}`);
console.log(`Key 'size': ${config["size"]}`);

delete config.timeout;
delete config["port"];
"#,
    );
}

/// Verifies `design/design.md` Sec 5.11 (async/await, spawn, Channel; with `httpGet` stub).
#[test]
fn design_md_5_11_async_spawn_channel() {
    assert_sample_ok(
        "design_5_11.inh",
        r#"
struct HttpResponse {
    body: string;
}

async function httpGet(url: string): Promise<HttpResponse> {
    return HttpResponse { body: url };
}

async function fetchUserData(userId: ulong): Promise<string> {
    console.log(`Fetching user ${userId}...`)
    let res = await httpGet(`https://api.example.com/users/${userId}`)
    return res.body
}

function computeHeavyTask(dataSize: int): int {
    let sum = 0
    for (let i = 0; i < dataSize; i += 1) {
        sum += i
    }
    return sum
}

async function main() {
    let userPromise = fetchUserData(100)
    let calcTask1 = spawn(() => computeHeavyTask(1000000))
    let calcTask2 = spawn(() => computeHeavyTask(2000000))

    let ch = new Channel<string>()
    spawn(() => {
        ch.send("Worker task completed!")
    })

    let userData = await userPromise
    let result1 = await calcTask1
    let result2 = await calcTask2
    let message = await ch.recv()

    console.log(`User: ${userData}, Results: ${result1}, ${result2}, Msg: ${message}`)
}
"#,
    );
}

// ===========================================================================
// 2. design/design_type_inference.md samples
// ===========================================================================

/// Verifies `design/design_type_inference.md` Sec 2.1 (numeric literals & reverse inference).
#[test]
fn design_type_inference_2_1_numeric_literals() {
    assert_sample_ok(
        "infer_2_1.inh",
        r#"
let x = 42;
let y = 3.14;
let z = x * 2;

let count: int = 10;

function sleep(ms: int) {}
sleep(100);

let flag = 1 << 4;

function sum(arr: int[]): int {
    let total = 0;
    for (let i = 0; i < arr.length; i += 1) {
        total += arr[i];
    }
    return total;
}
"#,
    );
}

/// Verifies `design/design_type_inference.md` Sec 3.1–3.4 (arrays, empty arrays, dicts, Option/Result).
#[test]
fn design_type_inference_3_collections_and_contextual() {
    assert_sample_ok(
        "infer_3.inh",
        r#"
let numbers = [1, 2, 3];
let fixed: int[3] = [1, 2, 3];
let mixedNums = [1, 2.5, 3];
let boxed: Object[] = [1, "hello"];

let list: int[] = [];
function getEmptyList(): string[] {
    return [];
}
function processItems(items: double[]) {}
processItems([]);

let scores = { "alice": 100, "bob": 95 };
let anyDict: Map<string, Object> = { "a": 1, "b": "x" };
let emptyStruct = {};
let emptyDict: Map<string, int> = {};
let key = "host";
let base = { "port": "8080" };
let merged = { ...base, [key]: "localhost" };

let name: string? = null;
function readFile(path: string): Result<string, int> {
    if (path == "") {
        return Err(404);
    }
    return Ok("data");
}
let r: Result<double, string> = Ok(10);
"#,
    );

    // Future Pattern C (flow-based empty array inference) is currently rejected with `E2008`.
    assert_sample_err(
        "infer_3_2_future_pattern_c.inh",
        r#"
let list = [];
list.push(10);
"#,
        SemaErrorCode::CannotInferWithoutContext,
    );
}

/// Verifies `design/design_type_inference.md` Sec 4–6 (variables, definite assignment, functions, arrows, generics).
#[test]
fn design_type_inference_4_5_6_vars_fns_generics() {
    assert_sample_ok(
        "infer_4_5_6.inh",
        r#"
const PI = 3.1415926535;
const flag = true;
const condition = false;

let x;
x = 10;

let value;
if (flag) {
    value = 100;
} else {
    value = 200;
}
console.log(value);

let result;
if (condition) {
    result = 42;
} else {
    result = 0;
}

function calculateArea(width: double, height: double) {
    return width * height;
}
function logMessage(msg: string) {
    console.log(`[LOG] ${msg}`);
}
function factorial(n: int): int {
    if (n <= 1) { return 1; }
    return n * factorial(n - 1);
}

let numbers = [1, 2, 3];
let doubled = numbers.map((v) => v * 2);
let predicate: (v: double) => bool = (v) => v > 0;

function identity<T>(v: T): T {
    return v;
}
let a = identity(10);
let b = identity("hello");

struct Pair<T, U> {
    first: T;
    second: U;
}
let pair = Pair { first: 10, second: "point" };

class Box<T> {
    value: T;
    constructor(v: T) { this.value = v; }
}
let boxed = new Box("Incolith");
"#,
    );
}

/// Verifies `design/design_type_inference.md` Sec 7.1–7.3 (switch narrowing, null check, `is`, type predicates).
#[test]
fn design_type_inference_7_narrowing_and_guards() {
    assert_sample_ok(
        "infer_7.inh",
        r#"
function parseNumber(s: string): Result<double, string> {
    return Ok(123.0);
}
let res = parseNumber("123");
switch (res) {
    case Ok(let val):
        console.log(`Value: ${val * 2}`);
    case Err(let err):
        console.log(`Failed: ${err}`);
}

function getName(): string? {
    return Some("Incolith");
}
function checkOptionalName() {
    let optionalName: string? = getName();
    if (optionalName != null) {
        console.log(optionalName.length);
        optionalName = null;
    }
}

class Entity {}
class Player extends Entity {
    public playerName: string = "Hero";
}

function processEntity(entity: Entity) {
    if (entity is Player) {
        console.log(`Player name: ${entity.playerName}`);
    }
}

function checkBoxedValue() {
    let boxed: Object = 42;
    if (boxed is int) {
        console.log(`Doubled: ${boxed * 2}`);
    }
}

class User {
    public canAccessAdmin(): bool { return false; }
}
class AdminUser extends User {
    public printRole() {}
}

function isAdmin(user: User): user is AdminUser {
    return user is AdminUser && user.canAccessAdmin();
}

function handleRequest(currentUser: User) {
    if (isAdmin(currentUser)) {
        currentUser.printRole();
    }
}
"#,
    );
}

// ===========================================================================
// 3. design/design_ffi.md samples
// ===========================================================================

/// Verifies all positive samples from `design/design_ffi.md` (Sec 2–5).
#[test]
fn design_ffi_all_positive_samples() {
    assert_sample_ok(
        "design_ffi_full.inh",
        r#"
import { FFI } from "incolith:ffi"

extern "C" {
    function puts(s: *const ubyte): int
    function printf(fmt: *const ubyte, ...): int
    function malloc(size: size_t): rawptr
    function free(ptr: rawptr): void
    function sqrt(x: double): double
    function getenv(name: *const ubyte): *const ubyte
    function fopen(path: *const ubyte, mode: *const ubyte): rawptr
    function fclose(file: rawptr): int
    function qsort(
        base: rawptr,
        nel: size_t,
        width: size_t,
        compar: (a: rawptr, b: rawptr) => int
    ): void
    let errno: int
    const stdout: rawptr
}

extern "C" function abs(x: int): int

#[link(name = "sqlite3")]
extern "C" {
    #[link_name = "sqlite3_open"]
    function sqliteOpen(filename: *const ubyte, ppDb: *rawptr): int
    #[link_name = "sqlite3_close"]
    function sqliteClose(pDb: rawptr): int
}

extern "stdcall" {
    function MessageBoxA(hWnd: rawptr, text: *const ubyte, caption: *const ubyte, uType: uint): int
}

extern "system" {
    function GetCurrentProcessId(): uint
}

function readErrno(): int {
    unsafe {
        return errno
    }
}

function calculate(): double {
    let mem = unsafe { malloc(1024) }
    if (mem == null) {
        panic("Out of memory")
    }
    defer unsafe { free(mem) }
    return unsafe { sqrt(16.0) }
}

function compareInts(a: rawptr, b: rawptr): int {
    unsafe {
        let valA = *(a as *const int)
        let valB = *(b as *const int)
        return valA - valB
    }
}

function sortArray(arr: int[10]) {
    unsafe {
        qsort(&arr as rawptr, 10, sizeof(int), compareInts)
    }
}

class AppContext {
    count: int = 0
}

function onEventCallback(userData: rawptr) {
    unsafe {
        let ctx = FFI.borrowRaw<AppContext>(userData)
        ctx.count += 1
    }
}

function runEventLoop() {
    let ctx = new AppContext()
    let rawCtx = FFI.intoRaw(ctx)
    defer unsafe {
        let _reclaimed = FFI.fromRaw<AppContext>(rawCtx)
    }
}

export extern "C" function mylib_add(a: int, b: int): int {
    return a + b
}

export extern "C" function mylib_sum(count: int, ...args: VaList): int {
    let total = 0
    for (let i = 0; i < count; i += 1) {
        total += unsafe { args.next<int>() }
    }
    return total
}

#[export_name = "MyLib_Multiply"]
export extern "C" function multiply(a: int, b: int): int {
    return a * b
}

export struct GoodPoint {
    x: double
    y: double
}

export enum ErrorCode {
    Ok = 0,
    InvalidArg = 1,
}

export extern "C" function goodFunction(pt: *GoodPoint, outCode: *ErrorCode): int {
    return 0
}

#[repr(packed)]
struct PackedHeader {
    magic: ushort
    length: uint
}

#[repr(union)]
struct FloatBits {
    f: float
    bits: uint
}

function inspectBits(x: float): uint {
    let fb = FloatBits { f: x }
    unsafe {
        return fb.bits
    }
}

function testPointerArithmetic() {
    let arr: int[4] = [10, 20, 30, 40]
    let pArr: *int = &arr as *int
    unsafe {
        let first = *pArr
        let second = pArr[1]
        let pThird = pArr + 2
        let third = *pThird
        let _sum = first + second + third
    }
}

function testCStrings() {
    let message = "Hello from Incolith!"
    let cStr = message.toCString()
    unsafe {
        puts(cStr.asPtr())
    }
    unsafe {
        puts(message.toCString().asPtr())
    }
    unsafe {
        puts(c"Fast path string without allocation")
    }
}

function getEnvironmentVariable(name: string): string? {
    let cName = name.toCString()
    let resPtr: *const ubyte = unsafe { getenv(cName.asPtr()) }
    if (resPtr == null) {
        return None
    }
    return Some(unsafe { string.fromCString(resPtr) })
}

function processFile(path: string): Result<void, string> {
    let cPath = path.toCString()
    let file = unsafe { fopen(cPath.asPtr(), c"rb") }
    if (file == null) {
        return Err("Failed to open file")
    }
    defer unsafe { fclose(file) }
    return Ok(())
}

interface Disposable {
    dispose(): void
}

class SafeSqliteDb implements Disposable {
    private handle: rawptr

    private constructor(handle: rawptr) {
        this.handle = handle
    }

    public static open(path: string): Result<SafeSqliteDb, int> {
        let handle: rawptr = null
        let cPath = path.toCString()
        let rc = unsafe { sqliteOpen(cPath.asPtr(), &handle) }
        if (rc != 0) {
            return Err(rc)
        }
        return Ok(new SafeSqliteDb(handle))
    }

    public dispose() {
        if (this.handle != null) {
            unsafe { sqliteClose(this.handle) }
            this.handle = null
        }
    }
}

function execute(): Result<void, int> {
    using db = try SafeSqliteDb.open("test.db")
    return Ok(())
}
"#,
    );

    // Split negative `badFunction` sample from `design/design_ffi.md` Sec 3.3.
    assert_sample_err(
        "design_ffi_bad_fn.inh",
        r#"
export extern "C" function badFunction(s: string, arr: int[]): Result<int, string> {
    return Ok(0)
}
"#,
        SemaErrorCode::NotFfiSafe,
    );
}

// ===========================================================================
// 4. design/design_corelib.md samples & `"incolith_core"` virtual module
// ===========================================================================

/// Verifies explicit `"incolith_core"` imports share exact symbol/type identity with Prelude
/// and covers all implemented Prelude APIs from `design/design_corelib.md`.
#[test]
fn design_corelib_incolith_core_and_prelude_apis() {
    let out = assert_sample_ok(
        "corelib_full.inh",
        r#"
import * as Core from "incolith_core"
import { Object, Option, Result, Some, None, Ok, Err, Array, Map, Disposable, Channel, console, panic } from "incolith_core"

class Resource implements Disposable {
    dispose() {}
}

function exerciseCore(flag: bool): int {
    // Object & primitive methods
    let o1: Object = 42
    let o2: object = o1
    let _eq: bool = o1.equals(o2)
    let _h: int = o1.getHashCode()
    let _s: string = 42.toString()

    // string & CString (including length: size_t)
    let str = "hello"
    let _len: int = str.length
    let _ch: char = str[0]
    let _sub: string = str.substring(1, 3)
    let cs = str.toCString()
    let _clen: size_t = cs.length
    let _ptr: *const ubyte = cs.asPtr()
    let _fromC: string = unsafe { string.fromCString(_ptr) }

    // Option<T> (identical to Core.Option<T> and T?)
    let opt1: Option<int> = Some(10)
    let opt2: Core.Option<int> = opt1
    let opt3: int? = opt2
    let _isS: bool = opt3.isSome()
    let _isN: bool = opt3.isNone()
    let _u1: int = opt3.unwrap()
    let _u2: int = opt3.unwrapOr(0)

    // Result<T, E>
    let res1: Result<int, string> = Ok(1)
    let res2: Core.Result<int, string> = flag ? res1 : Err("bad")
    let _isOk: bool = res2.isOk()
    let _isErr: bool = res2.isErr()
    let _ru: int = res2.unwrapOr(0)
    if (res2.isErr()) {
        let _x = res2.unwrap()
    }

    // Array<T>, T[N], Map<K, V>
    let arr: Array<int> = new Array<int>()
    arr.push(1)
    let _p: int? = arr.pop()
    let _sl: int[] = arr.slice(0)
    let _mapped: int[] = arr.map((x) => x + 1)
    let fix: int[2] = [1, 2]
    let _fl: int = fix.length
    let _fsl: int[] = fix.slice(0, 1)

    let m: Map<string, int> = new Map<string, int>()
    m.set("a", 1)
    let _sz: int = m.size
    let _hs: bool = m.has("a")
    let _ks: string[] = m.keys()
    let _vs: int[] = m.values()
    let _dl: bool = m.delete("a")
    m.clear()

    // Disposable, Channel, console, panic
    using r = new Resource()
    let ch: Channel<int> = new Channel<int>()
    ch.send(1)
    console.write("hi")
    console.log("done", _u1, _u2, _ru, _fl, _sz, _h, _s, _sub, _fromC, _clen, _len, _ch, _eq, _isS, _isN, _isOk, _isErr, _p, _sl.length, _mapped.length, _fsl.length, _hs, _ks.length, _vs.length, _dl)
    if (flag == false && false) {
        panic("unreachable")
    }
    return 0
}
"#,
    );

    // Confirm `"incolith_core"` exports reuse exact Prelude SymbolIds.
    let core_mod = out
        .model
        .module_by_name("incolith_core")
        .expect("incolith_core built-in module must exist");
    assert_eq!(core_mod.export("Object"), Some(out.model.prelude.object));
    assert_eq!(core_mod.export("Option"), Some(out.model.prelude.option));
    assert_eq!(core_mod.export("Result"), Some(out.model.prelude.result));
    assert_eq!(core_mod.export("Some"), Some(out.model.prelude.option_some));
    assert_eq!(core_mod.export("None"), Some(out.model.prelude.option_none));
    assert_eq!(core_mod.export("Ok"), Some(out.model.prelude.result_ok));
    assert_eq!(core_mod.export("Err"), Some(out.model.prelude.result_err));
    assert_eq!(core_mod.export("Array"), Some(out.model.prelude.array));
    assert_eq!(core_mod.export("Map"), Some(out.model.prelude.map));
    assert_eq!(core_mod.export("console"), Some(out.model.prelude.console));
    assert_eq!(core_mod.export("panic"), Some(out.model.prelude.panic));
}
