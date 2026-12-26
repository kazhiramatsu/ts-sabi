/**
 * A point in the local coordinate system.
 * @typedef {object} Point
 * @property {number} x
 * @property {number} y
 * @property {?string} [label]
 */

/**
 * @callback Visit
 * @param {!Point} point
 * @returns {boolean}
 */

/** @import { Collection } from "./types" */

/**
 * Render a {@link Point} with {@linkcode View#draw} or {@linkplain View}.
 * @author Demo
 * @class
 * @augments {Base}
 * @implements {Collection<Point>}
 * @see View#draw
 */
class View extends Base {
    /** @private */
    hidden = false;

    /**
     * @protected
     * @readonly
     * @type {Point[]}
     */
    points = [];

    /**
     * @public
     * @override
     * @param {Visit} visit
     * @throws {RangeError} If no point passes the test.
     */
    draw(visit) {
        if (!this.points.some(visit)) throw new RangeError();
    }
}

/**
 * @template T
 * @this {View}
 * @param {T} value
 * @param {number=} count
 * @param {...string} labels
 * @returns {T}
 * @deprecated Use the visitor API.
 */
function record(value, count, ...labels) {
    return value;
}

/**
 * @overload
 * @param {string} text
 * @returns {Point}
 */
/**
 * @param {*} text
 * @returns {Point}
 */
function parse(text) {
    return JSON.parse(text);
}

/** @satisfies {Point} */
const origin = { x: 0, y: 0 };

/** @enum {string} */
const Direction = { north: "N", east: "E" };
