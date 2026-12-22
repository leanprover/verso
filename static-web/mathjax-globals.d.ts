// Declarations for MathJax's global object, as far as Verso's scripts use it, and for the math
// renderer that pages share. MathJax's npm package doesn't include type declarations.

/** The configuration that a page gives MathJax before MathJax loads. */
interface MathJaxConfig {
    loader: { paths: Record<string, string> };
    output: { font: string };
    startup: { typeset: boolean; pageReady(): Promise<void> };
}

/** MathJax once it has loaded, when it replaces the configuration. */
interface MathJaxObject {
    startup: { defaultPageReady(): Promise<void> };
    typesetPromise(roots: Element[]): Promise<void>;
    typesetClear(roots: Node[]): void;
}

/** Renders the math in content that scripts add to a page, such as hovers. */
interface VersoMath {
    /** Typesets the math elements inside `root`. */
    render(root: ParentNode): void;
    /** Releases the math inside `root`, such as the content of a hover that's removed. */
    clear?(root: Node): void;
}

interface Window {
    MathJax?: MathJaxConfig | MathJaxObject;
    /** The MathJax font that math is rendered in, such as `mathjax-stix2`. */
    versoMathJaxFont?: string;
    /** The page's math renderer, if it has one. */
    versoMath?: VersoMath;
}
