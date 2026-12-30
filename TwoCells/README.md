# Complete mappings of three-layer semigroups with two extra sandwich entries

三层半群夹心矩阵在十字外增加两格时的完全映射判据

The top layer is a rectangular band with countably infinite row and column sets. The middle layer has two natural-number indices and a finite local group. The bottom is a nonempty finite right zero band with a designated fallback element. Assume the compatibility and common-action conditions in the report. For sandwich support consisting of finitely many full rows and columns (at least one of each) and exactly two further cells, we characterize the existence of a bijection F with xF(x) also bijective. The criterion uses the cross widths, infinitude of both action images counting only defined outputs, the sizes of the complements of each axis union its corresponding image, and endpoint weights. It includes a mixed cap when one extra cell hits both images and the other misses both. In a separate example on M₂(F₅), F and XF(X) are bijective with 617 distinct sums. The companion certificate attains 625 distinct sums while keeping F and XF(X) bijective.

Research software and technical report. The verification notes specify the scope of formal proofs, finite checks and written arguments. AI systems assisted with research, drafting and review. This record makes no claim of priority or human peer review.

QingCaiA · [Previous version](https://zenodo.org/records/25748775)

Related general question on infinite semigroups, [Problem 15.2](https://arxiv.org/pdf/2608.25092#page=59). The hypotheses here restrict both the support and the actions. The later five-element-field solution is in the [matrix series](https://github.com/QingCaiA/simultaneous-ring-mappings).

## 报告与复算

每个目录可单独阅读。进入对应目录后运行表中的命令。软件包保留各阶段的记号，后续章节更新的结论优先。

|专题|正文|核验范围|离线检查|
|---|---|---|---|
|两格判据|[正文](Capacity/研究结论.md)|[核验](Capacity/验收报告.md)|`python -B -X utf8 check.py` · `python -B -X utf8 R10/local_sums.py` · `python -B -X utf8 R10/full625.py`|

表中命令复算有限数据或检查随附记录。完整 Lean 重编请按核验章节操作。原始报告内的验收次数指研究阶段。此版逐文件核对所附 Lean 源码，未重新执行全部内核重放。原始验收日志中的本机路径已作替换。涉及脚本默认值与日志路径变动时，PublicNormalization.json 给出变更前后的散列。内部审查对话不随包分发。

For Lean drivers that use a JSON configuration, provide lean-config.json with "lean" set to the Lean executable and "packages" set to the list of compiled package paths. Use --config where available or QUARTIC_CONFIG in the nine-colour project. Use the specified Lean version and the exact dependencies in each lock file.

Upstream notices and licences are retained in their respective directories. See also the licence information in the associated Zenodo record.
