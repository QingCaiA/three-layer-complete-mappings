# Complete mappings of layered regular semigroups

A complete mapping is a bijection F for which x ↦ xF(x) is also bijective. The studies below give existence criteria for three-layer models and determine when a prescribed set of pairs can first prevent extension in a special case. The model uses a countably infinite rectangular band, a Rees layer over a finite group and a nonempty finite right-zero bottom layer. Each result requires the compatibility and action hypotheses in its report.

**分层正则半群的完全映射**　完全映射是使 x ↦ xF(x) 也为双射的双射 F。这里研究三层模型的存在判据，以及特定情形下阻止延拓所需的最少指定配对数。模型由可数无限矩形带、有限群上的 Rees 中层和非空有限右零底层构成。各项结论要求报告列出的相容性与作用条件，一般无限正则半群分类仍开放。

| Study · 专题 | Scope · 适用范围 |
| --- | --- |
| [Layer structure · 分层结构](#base-results) | Support, partial actions and the fallback rule determine the scope of the base model.<br>基础模型列明支撑、部分作用与零格跌落规则。 |
| [One extra cell · 十字外一格](ExtraCell/README.md) | The Lean criterion uses capacity inequalities for common partial index actions. The mixed-endpoint extension for varying actions has a written proof only.<br>共同的部分指标作用下，用容量不等式判定存在性，已在 Lean 中形式化。变作用下的混合端点扩展仅有纸笔证明。 |
| [Two extra cells · 十字外两格](TwoCells/README.md) | Under the common-action assumptions, the support consists of finitely many full rows and columns, at least one of each, plus exactly two cells. The criterion accounts for endpoint weights.<br>在共同作用等前提下，支撑由有限条整行与整列及十字外恰好两格构成，整行整列各至少一条。判据计入端点权重。 |
| [Partial assignments · 指定配对的延拓](PartialAssignments/README.md) | With trivial local group, identity actions on both sides, a full columns and b full rows (a, b ≥ 1), the smallest legal assignment that cannot extend has a + b + 1 pairs if the two extra cells share a row or column, and a + b + 2 otherwise. Written proof.<br>局部群平凡且双侧作用恒等时，设有 a 个完整列、b 个完整行，a、b 均为正。十字外两格若共行或共列，最短不可延拓合法预排有 a + b + 1 对，否则为 a + b + 2 对。此项为纸笔证明。 |

<details>
<summary>Study notes and verification · 研究说明与核验范围</summary>

## [Minimum nonextendible partial complete mappings in three-layer semigroups](PartialAssignments/README.md)

平凡局部群、双侧恒等作用下，确定十字外两格的最短失败预排长度。

With trivial local group and identity actions, a cross of widths a and b plus two off-cross entries has minimum nonextendible seed size a+b+1 for a shared endpoint and a+b+2 otherwise.

Technical report with a written proof. AI systems assisted with research, drafting and review. No claim of priority or human peer review is made.

[Report, source and verification](PartialAssignments/README.md) · [Previous revision](https://github.com/QingCaiA/three-layer-complete-mappings/tree/bbcb9acffbb5055d2e4dbef37a22e17f71decdf6)

## [Complete mappings of three-layer semigroups with two extra sandwich entries](TwoCells/README.md)

三层半群夹心矩阵在十字外增加两格时的完全映射判据

The top layer is a rectangular band with countably infinite row and column sets. The middle layer has two natural-number indices and a finite local group. The bottom is a nonempty finite right zero band with a designated fallback element. Assume the compatibility and common-action conditions in the report. For sandwich support consisting of finitely many full rows and columns (at least one of each) and exactly two further cells, we characterize the existence of a bijection F with xF(x) also bijective. The criterion uses the cross widths, infinitude of both action images counting only defined outputs, the sizes of the complements of each axis union its corresponding image, and endpoint weights. It includes a mixed cap when one extra cell hits both images and the other misses both. In a separate example on M₂(F₅), F and XF(X) are bijective with 617 distinct sums. The companion certificate attains 625 distinct sums while keeping F and XF(X) bijective.

Research software and technical report. The verification notes specify the scope of formal proofs, finite checks and written arguments. AI systems assisted with research, drafting and review. This record makes no claim of priority or human peer review.

[Report and source](TwoCells/README.md) · [Previous snapshot](https://github.com/QingCaiA/three-layer-complete-mappings/tree/a706673e462281ed8e3cf934ea06d283f9a2a6b9)

---

## [Complete mappings of three-layer semigroups with one extra sandwich matrix entry](ExtraCell/README.md)

三层半群十字支撑外增加一个非零格时的完全映射存在判据

We study complete mappings in a specified three-layer model with a countably infinite rectangular band, a Rees layer over a finite group and a nonempty finite right-zero bottom layer. For common partial index actions we formalize in Lean an exact existence criterion via capacity inequalities for a sandwich matrix with cross-shaped support plus one nonzero entry. We also formalize a rectangle test for a finite residual pattern. A mixed-endpoint extension for varying actions has a paper proof only. The general infinite regular semigroup problem remains open.

OpenAI Codex generated mathematical arguments, Lean code and documentation. Gemini Helium assisted with literature searches and static review of drafts. This software release includes a technical report. It has not undergone human peer review and makes no claim of priority.

[Report and source](ExtraCell/README.md) · [Previous snapshot](https://github.com/QingCaiA/three-layer-complete-mappings/tree/276e821f4a826ff6a09e85467853d91365541e27)

</details>

## Base results

**分层正则半群的完全映射与底层障碍**

**Complete mappings of a class of layered regular semigroups**

QingCaiA · 2026-12-27 · 技术报告与可复核材料 / Technical report and verification materials

固定可数矩形带顶层、带任意有限群与支撑标签的可数 Rees 中层、指定相容部分双平移和零格跌落规则。按支撑及左右漏集给出有限右零底层的全分支充要条件，刻画改用可数无限底层后答案翻转的条件。另附同序主因子不能单独判定存在性的构造。

For the specified countable three-layer model with finite local group, compatible partial bitranslations and a right-zero bottom, the package gives existence criteria for complete mappings and identifies when changing the bottom changes the answer. The finite frame uses actual factor pairs. Extracting the frame and the representative families from arbitrary infinite input is not claimed to be effective.

## 阅读顺序

从 [A4 主定理](A4/研究结论.md) 开始，配合 [完整论证](A4/详细证明.md)、[底层补证](补充证明.md)、[声明](A4/声明对照.md) 和 [复现](A4/复现说明.md)。A1、A2、A3A、A3B 依次保存起始反例、群提升、无限底层和有限理想部分，分别独立核验。包含同一定理的多个版本只计一次。

附录第 3 节独立展开改变底层所需的关键充分方向。完整主文采用定理三的编号，对应 [Comparison](A4/Lean/Comparison.lean) 的比较结论。

## 结论的适用范围

仅处理列明的支撑、局部群、底层作用和连接规则。有限候选存在性不能读作任意黑箱上的停机判定。一般无限正则半群分类仍开放。

## 来源和相关工作

[原问题 15.2](https://arxiv.org/pdf/2608.25092#page=59) · [Rees 前作](https://doi.org/10.5281/zenodo.25112920) · [逆半群前作](https://doi.org/10.5281/zenodo.25585423)

## 复现与归属

此合辑按研究对象收录稿件、证明源码、锁定信息和历史检查记录。Lean 4.36.0。保留了各工程的隔离目录，重复依赖和声明不能累加为新成果。包含相同模块名的工程必须分开构建。依赖不随包分发，按各目录中的清单和说明准备。先按 UTF-8 读取文件，保持原有换行。若须指定工具目录，请把示例中的路径换为当地实际路径。带有原作者授权、归属和历史说明的文件按原样保留。历史说明内相对于旧仓库的链接应在相应旧版本查看。

在本目录运行 \`python -I -B -X utf8 verify_bundle.py\`，仅核对文件内容与目录清单。重新编译和内核检查须另按各工程说明执行。内层摘要随复现路径或文稿的更正重新生成，证明源码与源包逐字节一致。数学结论由各工程的实际声明限定。独立复查者应核对原文和形式声明是否对应。

本工作由 QingCaiA 发起和选择研究方向，OpenAI Codex 参与数学推导、程序、形式化及材料整理。材料经过 AI 辅助审读，未取得独立人类同行评议或全球优先权认证。原文件中的历史状态按其形成时间理解。各子目录已有的许可和归属按其原文适用，本合辑不为其余材料新增授权。
