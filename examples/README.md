# From a two-object word to a sharp decision

[Return to the project](../README.md) · [中文导读](../README.zh-CN.md)

Run from the repository root with Python 3.10+.

~~~sh
python3 -B verify/tiny.py
python3 -B verify/showcase.py
python3 -B verify/showcase_build.py
python3 -B verify/showcase_test.py --full
~~~

## Four requests

[Two objects](two-objects.json) is the example in §1 of the [technical supplement](../paper/single-tape-supplement.pdf). The small object is 0, the large one is 1, and the word is `0 1 0 1`. With two units of capacity, holding object 1 from its first to its second visit saves two units of cost under optional loading. Forced service of object 0 would interrupt this stay. The symmetric obstruction prevents retaining object 0. A budget of 5 therefore separates the policies. [The enumerator](../verify/tiny.py) considers every allowed inventory history, every subset of intervals, and all aligned placements. Its output also gives both encodings of the cache fields.

## A one-unit gap

All four larger examples use capacity 20, sizes 1 and 2, 630 objects and 1,260 requests. The minimum bill is the same under both policies and both storage rules for each row here.

| File | Fees | Target saving | Budget | Minimum bill | Small and large hits in one optimum |
|---|---|---:|---:|---:|---|
| [equal-yes](direct/equal-yes.json) | 1, 1 | 460 | 800 | 800 | 260, 200 |
| [equal-no](direct/equal-no.json) | 1, 1 | 460 | 800 | 801 | 259, 200 |
| [size-yes](direct/size-yes.json) | 1, 2 | 660 | 1,144 | 1,144 | 260, 200 |
| [size-no](direct/size-no.json) | 1, 2 | 660 | 1,144 | 1,145 | 259, 200 |

These are the homogeneous clauses in §4 of the [main paper](../paper/two-sizes-suffice.pdf). The first clause repeats the negation of $x$ three times. The second is $(x,x,y)$ for YES and $(x,x,x)$ for NO. The two variable pairs are retained in both cases. This example starts after the conversion from signed formulas.

### Reading the records

- `sizes` gives object sizes by zero-based index. Each index occurs exactly twice in `word`. The interval from its first to its second occurrence is half open. `fees` is indexed by size minus one.
- `occupied` gives the fractional solution in units of space. `gap_prices` gives dual prices after events, with denominator `scale`. The total interval price times the object's size equals its fee. Hence capacity times total price bounds the saving by `target`. Every positive-price gap must be full to attain it.
- Each entry of `fallback` is twice a permanent address plus a retention bit. This plan costs `budget` plus one. Positive examples have an `exact` plan. In `equal-no`, `change` is a plan for **different fees**.

[The reader](../verify/showcase.py) works from the records alone. It tests the fractional point, including the service constraints and full column rank on the 72 partial coordinates by elimination modulo two. It searches for whole solutions by grouping future releases and enforcing fullness at positive-price gaps. A negative verdict already holds in the aggregate model. Physical replay of the fallback bounds the miss cost in the strictest model. Together these certify the stated optima.

[The generator](../verify/showcase_build.py) compares all four files byte for byte. [The small exhaustive check](../verify/showcase_test.py) compares the reader against subset enumeration and tests corrupt certificates.

### Why change the fees?

Keep the order in `equal-no` but charge 1 and 2. The `change` plan has 258 small hits and 201 large hits. Its saving is 660 and the bill is **1,144**. The separately built `size-no` word has a different order and costs **1,145**. The common-word result for the two loading policies fixes the fees first. Section 8 studies the regions in which a single order suffices across fees.
