# Complete mappings of three-layer semigroups with one extra sandwich matrix entry

三层半群十字支撑外增加一个非零格时的完全映射存在判据

We study complete mappings in a specified three-layer model with a countably infinite rectangular band, a Rees layer over a finite group and a nonempty finite right-zero bottom layer. For common partial index actions we formalize in Lean an exact existence criterion via capacity inequalities for a sandwich matrix with cross-shaped support plus one nonzero entry. We also formalize a rectangle test for a finite residual pattern. A mixed-endpoint extension for varying actions has a paper proof only. The general infinite regular semigroup problem remains open.

OpenAI Codex generated mathematical arguments, Lean code and documentation. Gemini Helium assisted with literature searches and static review of drafts. This software release includes a technical report. It has not undergone human peer review and makes no claim of priority.

QingCaiA · [Previous archive](https://zenodo.org/records/25681018)

## Reading guide

The frame and action hypotheses matter. See [the model](数学证明.md) and [the separate varying-action supplement](单端命中.md). This is a special case related to [Problem 15.2](https://arxiv.org/pdf/2608.25092#page=59).

### 十字外一格与有限余图

[Report](研究结论.md) · [Lean](Lean/T2Cell.lean) · [Verification or companion evidence](核验说明.md)

From the release directory with Python 3.11 or later run the following finite or archived-evidence checks.

~~~text
python -B -X utf8 compare.py
python -B -X utf8 prooflinks.py
python -B -X utf8 crosscheck.py
~~~

## Scope and reuse

This archive contains the new module or modules of the series. The links above point to the relevant verification instructions and inherited inputs. Archived Lean checks refer to the supplied formal statements and their assumptions. Rechecking the archive does not rerun every Lean build. Where used, LEAN_BIN denotes the selected distribution’s bin directory and LEAN_PACKAGES the directory of prebuilt Lake packages. Paths in the verification guides have been made portable. The original Lean files are unchanged.

Earlier and third-party materials retain their notices. See the associated Zenodo record for licensing.
