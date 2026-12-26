import "./setup";
import main, { value, type Input as Request } from "./api";
import type * as Types from "./types";
import data from "./data.json" with { type: "json" };
import config from "./config.json" with { type: "json" };
import legacy = require("./legacy");
import defer * as lazy from "./lazy";
import source bytes from "./module.wasm";

export * from "./public";
export * as tools from "./tools";
export { value as result, type Request };
export { default as config } from "./config.json" with { type: "json" };
export default main(data, config, lazy, bytes, legacy);

const origin = import.meta.url;
const api = await import("./api");
