"use strict";
Object.defineProperty(exports, "__esModule", { value: true });
var DynamicFonts_js_1 = require("@mathjax/src/cjs/output/chtml/DynamicFonts.js");
var chtml_js_1 = require("../../chtml.js");
var Direction_js_1 = require("@mathjax/src/cjs/output/common/Direction.js");
chtml_js_1.MathJaxScholaFont.dynamicSetup('', 'stretchy', (0, DynamicFonts_js_1.AddFontIds)({
    '': {
        'normal': {
            0x2320: [1.242, 0, .792],
            0x2321: [1.224, .018, .792],
            0x23B2: [.965, 0, 1.527],
            0x23B3: [.792, .15, 1.527]
        },
        'bold': {},
        '-size3': {
            0x222B: [.986, .466, .722],
            0x222C: [.986, .466, 1.134],
            0x222D: [.986, .466, 1.546],
            0x222E: [.986, .466, .79],
            0x222F: [.986, .466, 1.202],
            0x2230: [.986, .466, 1.614],
            0x2231: [.986, .466, .836],
            0x2232: [.986, .466, .783],
            0x2233: [.986, .466, .783],
            0x2A0C: [.986, .466, 1.958],
            0x2A11: [.986, .466, .836]
        },
        '-size4': {
            0x222B: [1.298, .778, .77],
            0x222C: [1.298, .778, 1.22],
            0x222D: [1.298, .778, 1.67],
            0x222E: [1.298, .778, .842],
            0x222F: [1.298, .778, 1.292],
            0x2230: [1.298, .778, 1.742],
            0x2231: [1.298, .778, .887],
            0x2232: [1.298, .778, .833],
            0x2233: [1.298, .778, .833],
            0x2A0C: [1.298, .778, 2.12],
            0x2A11: [1.298, .778, .887]
        },
        '-size5': {
            0x222B: [1.502, .982, .792],
            0x222C: [1.502, .982, 1.257],
            0x222D: [1.502, .982, 1.722],
            0x222E: [1.502, .982, .868],
            0x222F: [1.502, .982, 1.333],
            0x2230: [1.502, .982, 1.798],
            0x2231: [1.502, .982, .912],
            0x2232: [1.502, .982, .858],
            0x2233: [1.502, .982, .858],
            0x2A0C: [1.502, .982, 2.187],
            0x2A11: [1.502, .982, .912]
        },
        '-size6': {
            0x222B: [1.747, 1.227, .818],
            0x222C: [1.747, 1.227, 1.301],
            0x222D: [1.747, 1.227, 1.784],
            0x222E: [1.747, 1.227, .896],
            0x222F: [1.747, 1.227, 1.379],
            0x2230: [1.747, 1.227, 1.862],
            0x2231: [1.747, 1.227, .939],
            0x2232: [1.747, 1.227, .885],
            0x2233: [1.747, 1.227, .885],
            0x2A0C: [1.747, 1.227, 2.267],
            0x2A11: [1.747, 1.227, .939]
        },
        '-lf-tp': {
            0x222B: [1.19, 0, .818],
            0x222C: [1.19, 0, 1.301],
            0x222D: [1.19, 0, 1.784],
            0x2A0C: [1.19, 0, 2.267]
        },
        '-rt-bt': {
            0x222B: [1.19, 0, .818],
            0x222C: [1.19, 0, 1.301],
            0x222D: [1.19, 0, 1.784],
            0x2A0C: [1.19, 0, 2.267]
        },
        '-ex-md': {
            0x222C: [.594, 0, 1.301],
            0x222D: [.594, 0, 1.784],
            0x2A0C: [.594, 0, 2.267]
        }
    }
}, 'GS'), {
    0x2140: {
        dir: Direction_js_1.V,
        sizes: [1.143, 1.612],
        variants: [0, 2]
    },
    0x220F: {
        dir: Direction_js_1.V,
        sizes: [1.019, 1.445],
        variants: [0, 2]
    },
    0x2210: {
        dir: Direction_js_1.V,
        sizes: [1.019, 1.445],
        variants: [0, 2]
    },
    0x2211: {
        dir: Direction_js_1.V,
        sizes: [1.185, 1.623],
        variants: [0, 2]
    },
    0x222B: {
        dir: Direction_js_1.V,
        sizes: [1.119, 1.217, 1.453, 1.737, 2.077, 2.485, 2.975],
        variants: [0, 1, 3, 2, 4, 5, 6],
        stretch: [0x222B, 0x23AE, 0x222B],
        stretchv: [2, 0, 3],
        HDW: [.819, .299, .818]
    },
    0x222C: {
        dir: Direction_js_1.V,
        sizes: [1.119, 1.217, 1.453, 1.737, 2.077, 2.485, 2.975],
        variants: [0, 1, 3, 2, 4, 5, 6],
        stretch: [0x222C, 0x222C, 0x222C],
        stretchv: [2, 1, 3],
        HDW: [.819, .299, 1.301]
    },
    0x222D: {
        dir: Direction_js_1.V,
        sizes: [1.119, 1.217, 1.453, 1.737, 2.077, 2.485, 2.975],
        variants: [0, 1, 3, 2, 4, 5, 6],
        stretch: [0x222D, 0x222D, 0x222D],
        stretchv: [2, 1, 3],
        HDW: [.819, .299, 1.784]
    },
    0x222E: {
        dir: Direction_js_1.V,
        sizes: [1.119, 1.217, 1.453, 1.737, 2.077, 2.485, 2.975],
        variants: [0, 1, 3, 2, 4, 5, 6]
    },
    0x222F: {
        dir: Direction_js_1.V,
        sizes: [1.119, 1.217, 1.453, 1.737, 2.077, 2.485, 2.975],
        variants: [0, 1, 3, 2, 4, 5, 6]
    },
    0x2230: {
        dir: Direction_js_1.V,
        sizes: [1.119, 1.217, 1.453, 1.737, 2.077, 2.485, 2.975],
        variants: [0, 1, 3, 2, 4, 5, 6]
    },
    0x2231: {
        dir: Direction_js_1.V,
        sizes: [1.119, 1.217, 1.453, 1.737, 2.077, 2.485, 2.975],
        variants: [0, 1, 3, 2, 4, 5, 6]
    },
    0x2232: {
        dir: Direction_js_1.V,
        sizes: [1.119, 1.217, 1.453, 1.737, 2.077, 2.485, 2.975],
        variants: [0, 1, 3, 2, 4, 5, 6]
    },
    0x2233: {
        dir: Direction_js_1.V,
        sizes: [1.119, 1.217, 1.453, 1.737, 2.077, 2.485, 2.975],
        variants: [0, 1, 3, 2, 4, 5, 6]
    },
    0x22A2: {
        dir: Direction_js_1.V,
        sizes: [.671, .821],
        variants: [0, 0],
        schar: [0x22A2, 0x27DD]
    },
    0x22A3: {
        dir: Direction_js_1.V,
        sizes: [.671, .821],
        variants: [0, 0],
        schar: [0x22A3, 0x27DE]
    },
    0x22A4: {
        dir: Direction_js_1.V,
        sizes: [.671, .821],
        variants: [0, 0],
        schar: [0x22A4, 0x27D9]
    },
    0x22A5: {
        dir: Direction_js_1.V,
        sizes: [.671, .821],
        variants: [0, 0],
        schar: [0x22A5, 0x27D8]
    },
    0x22C0: {
        dir: Direction_js_1.V,
        sizes: [1.003, 1.448],
        variants: [0, 2]
    },
    0x22C1: {
        dir: Direction_js_1.V,
        sizes: [1.003, 1.448],
        variants: [0, 2]
    },
    0x22C2: {
        dir: Direction_js_1.V,
        sizes: [1.003, 1.437],
        variants: [0, 2]
    },
    0x22C3: {
        dir: Direction_js_1.V,
        sizes: [1.003, 1.437],
        variants: [0, 2]
    },
    0x2A00: {
        dir: Direction_js_1.V,
        sizes: [.939, 1.217],
        variants: [0, 2]
    },
    0x2A01: {
        dir: Direction_js_1.V,
        sizes: [.939, 1.217],
        variants: [0, 2]
    },
    0x2A02: {
        dir: Direction_js_1.V,
        sizes: [.939, 1.217],
        variants: [0, 2]
    },
    0x2A03: {
        dir: Direction_js_1.V,
        sizes: [1.003, 1.437],
        variants: [0, 2]
    },
    0x2A04: {
        dir: Direction_js_1.V,
        sizes: [1.003, 1.437],
        variants: [0, 2]
    },
    0x2A05: {
        dir: Direction_js_1.V,
        sizes: [.985, 1.419],
        variants: [0, 2]
    },
    0x2A06: {
        dir: Direction_js_1.V,
        sizes: [.985, 1.419],
        variants: [0, 2]
    },
    0x2A09: {
        dir: Direction_js_1.V,
        sizes: [.811, 1.021],
        variants: [0, 2]
    },
    0x2A0C: {
        dir: Direction_js_1.V,
        sizes: [1.119, 1.217, 1.453, 1.737, 2.077, 2.485, 2.975],
        variants: [0, 1, 3, 2, 4, 5, 6],
        stretch: [0x2A0C, 0x2A0C, 0x2A0C],
        stretchv: [2, 1, 3],
        HDW: [.819, .299, 2.267]
    },
    0x2A11: {
        dir: Direction_js_1.V,
        sizes: [1.119, 1.217, 1.453, 1.737, 2.077, 2.485, 2.975],
        variants: [0, 1, 3, 2, 4, 5, 6]
    }
});
//# sourceMappingURL=stretchy.js.map