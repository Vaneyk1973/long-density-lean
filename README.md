# A Lean verification of Long's cube-density theorem

**Cite v1.1.0** · Khmura, Ivan (2026) · Zenodo · [10.5281/zenodo.25798707](https://doi.org/10.5281/zenodo.25798707)

[One-page overview](paper/LongNote.pdf) · [Comparison and sharper row C](paper/AlternativeBounds.pdf) · [Original paper](https://hexagonmath.org/2612.08301v2) · [Verification](#reproduction)

This project formalizes Christopher D. Long's *Frankl's conjecture at cube density 3/50* (version 2, 26 December 2026) in Lean 4.37.1. It provides two proofs of the six numerical bounds in Long's Lemma 7. Both use Long's reduction to sections.

Let F be a finite union-closed family of finite sets whose union has n > 0 points. If

$$
50|F\cup\{\varnothing\}|\ge 3\cdot 2^n,
$$

then some point lies in strictly more than half of F, except when F consists of all unions of blocks of a partition of its union. The empty set is added only for the density test. The result includes a weighted statement. The unrestricted conjecture remains open here.

## Which proof should I read?

| Route | Formal statements | Lean proof | What it checks |
| --- | --- | --- | --- |
| Alternative estimates | [Four targets](replay/analytical/Challenge.lean) | [LiteratureChecked](Proofs/Analytical/Main/LiteratureChecked.lean) | All six weighted score bounds, the main theorem, the quantitative margin and the padding bound |
| Certificate replay | [Three consequences](replay/long_results/Challenge.lean) | [Final application](replay/long_results/Solution.lean) | The same three consequences via all 2,573 leaves of [Long's supplement](https://hexagonmath.org/src/2612.08301v2) |
| Sharper row C | [Three targets](replay/stronger_c/Challenge.lean) | [Proof](replay/stronger_c/Solution.lean) | Numerical coverage, the weighted section estimate and the three rational sums in Long's Section 6 |

**New in v1.1.0.** The alternative route obtains the intermediate bound $5/36$ for C before rounding to $139/1000$. The separate row C proof carries this value through to the weighted section. For the three branches used when $n \ge 9$, the largest section sum changes from $5759/96000$ to $3839/64000$. The gain is $1/192000$. The global theorem still uses $3/50$. We make no priority claim.

### Alternative estimates

The [five-page comparison](paper/AlternativeBounds.pdf) gives the parameters, the scalar proof for C and the effect on the section sum. The rows follow Long's labels. The following links lead to the relevant proof steps.

| Row | How the bound is obtained | Lean entry points |
| --- | --- | --- |
| A | Early cuts, then 20 blocks and four regions with 25, 24, 32 and 30 cases | [Coverage](Proofs/Analytical/Main/LongTargets.lean#L23), [final assembly](Proofs/Analytical/Trials/V3Entry7b1a40c0e93c6163140f13f7.lean#L10) |
| B | Dyadic cut mixtures through 5/24, then 31 ordered cases | [Early bounds](Proofs/Analytical/Trials/V3Frozen.lean#L2894), [later bounds](Proofs/Analytical/Trials/V3BatchCore.lean#L3477) |
| C | Cuts 1, 2 and 4, then a four-case scalar estimate | [Scalar lemma](Proofs/Analytical/Trials/V3Frozen.lean#L140), [weighted improvement](replay/stronger_c/Solution.lean) |
| D | Two boundary coefficients and cuts at the first nine powers of two | [Both caps](Proofs/Analytical/Trials/V3BatchCore.lean#L758) |
| E | Early unit cut, then six leading masses and two endpoint bounds | [Endpoint estimates](Proofs/Analytical/Trials/V3Frozen.lean#L600), [coverage](Proofs/Analytical/Main/AuditCE.lean#L23) |
| G | One parameter pair, 31 blocks and 18 threshold cases | [Full cap](Proofs/Analytical/Trials/V3Entryeff6a046a2d9e3aa0c12f861.lean#L15) |

The case counts and Long's leaf counts measure different operations. The alternative route still uses exact finite calculations. Its sources include the original table data and auxiliary lemmas about them. Building it requires no generated replay blocks. The two routes share foundational results and define some of the same intermediate names, so use their separate entry points.

### Certificate replay

1. [Leaf inventory](original/leaves.csv) and [input audit](original/inputs-audit.json). The six tables A, B, C, D, E and G contain 2,573 leaves across 58 ranges. The external input check covers 6,458,598 matrix cells.
2. [Integer proof](Proofs/DynamicProgramming/DPProof.lean) and [first comparison](replay/dp_exact/Challenge.lean). The generator translates the certificate into 512 Lean source blocks, omitted from the archive to save space. Every block has a recorded SHA-256 digest.
3. [JoinFinal.lean](Proofs/Results/JoinFinal.lean) combines the six tables in `Frankl.Literature.LongAudit.section8_sixCovered`. The [second comparison](replay/six_exact/Solution.lean) checks this conjunction.
4. [LongEnd.lean](Proofs/Results/LongEnd.lean) derives the main consequences under that conjunction. The [final comparison](replay/long_results/Solution.lean) supplies the proof of the conjunction to `longMain`, `longMargin` and `longPadding` in `Frankl.Literature`.

## Source map

| Directory | Contents |
| --- | --- |
| [Analytical](Proofs/Analytical) | [Main theorems](Proofs/Analytical/Main), [case proofs](Proofs/Analytical/Trials), [116 coefficient proofs](Proofs/Analytical/Coefficients), [table and support modules](Proofs/Analytical/Data) |
| [Results](Proofs/Results) | Six-table conjunction, its dependency check and the final theorems |
| [Foundations](Proofs/Foundations) | Union-closed families, preliminary results and certificate definitions |
| [Dynamic programming](Proofs/DynamicProgramming) | Integer bounds, optimality and rounding |
| [Six bits](Proofs/SixBits) | Proof for the first six coordinates |
| [Scaling](Proofs/Scaling) | Passage from integer certificates to real inequalities |
| [Tables](Proofs/Tables) | Table-specific proofs for [A](Proofs/Tables/A), [B](Proofs/Tables/B), [C](Proofs/Tables/C), [D](Proofs/Tables/D), [E](Proofs/Tables/E) and [G](Proofs/Tables/G) |
| [Coverage](Proofs/Coverage) | Rules combining ranges and checking coverage |
| `Proofs/Generated/` | Created locally by [the generator](generate_blocks.py) for the 512 integer proof blocks |

The certificate modules retain their v1.0.1 names and paths. Lake builds them under `LongCertificate` and the alternative route under `LongAnalytical`. Use a fresh checkout when switching from the flat v1.0.0 layout.

## Reproduction

Use a fresh copy on Linux. Python 3.10+ with its standard library suffices to check the shipped hashes, inventory and archived reports. This first step does not run Lean.

```sh
python3 -B audit.py
```

For compilation use Git, Bash, GNU coreutils, Lean 4.37.1 and the [pinned mathlib](https://github.com/leanprover-community/mathlib4/commit/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf). Run `lake exe cache get` once for dependencies. The paranoid verification commands require functioning bubblewrap. Temporary exports and fresh reports go to `.recheck/`. The standalone specifications intentionally use placeholders. Import proof modules separately from their specifications.

### Alternative route

```sh
lake build LongAnalytical
bash verify.sh analytical-export
```

The second command regenerates both exports, lists the six proof steps in the solution and checks the [SHA-256 hashes](replay/analytical/exports.sha256) against the original four-target run. It does not rerun the six checkers. To repeat the kernel checks and statement comparison, run the following command.

```sh
bash verify.sh analytical
```

### Sharper row C

```sh
bash verify.sh stronger-c
```

This smaller target builds its own prerequisites, checks the three new proofs and compares them with their specifications. See the [proof report](replay/stronger_c/check.json) and [comparison](replay/stronger_c/comparison.json).

### Original certificate

```sh
python3 -B generate_blocks.py
python3 -B audit.py
lake build LongCertificate
```

The generator reconstructs the omitted 512 blocks and checks every digest. An existing block with different contents stops generation. Allow several hundred MiB for generation alone. To repeat generation, the incremental build and the three central certificate checks (`dp_exact`, `six_exact`, `long_results`), run `bash verify.sh certificate`. The no-argument invocation preserves this behaviour. A full replay is resource intensive.

## Verification record and scope

- **27 December 2026.** The analytical run passed [kernel checking](reports/check.json) and [comparison](reports/comparison.json) on four declarations. The released challenge imports only the definitions and math prerequisites. The exported challenge and solution reproduced the historical hashes on a fresh build.
- **29 December 2026.** The [certificate audit](reports/REPORT.json) completed. The historical [reports directory](reports) includes both routes, with 619 proof reports and eight comparison reports in total. The [final certificate reports](reports/checks/final) include intermediate runs. The release script reproduces the main targets. The full historical run was not repeated for this packaging change.
- **29 December 2026.** A separate run for the sharper C estimate passed both checks on three declarations. Its two receipts are in [replay/stronger_c](replay/stronger_c), outside the historical counts.

All recorded runs used the standard axiom allowlist of `propext`, `Classical.choice` and `Quot.sound`. The six checkers accepted the exported proofs. The comparator checks agreement with the Lean specifications. The match to Long's JSON is checked externally, and the transcription of the mathematical statements remains open to review.

To rebuild the notes, run `pdflatex LongNote.tex` and `pdflatex AlternativeBounds.tex` twice each in `paper/`.

## Attribution

The theorem, certificate and original checker are due to **Christopher D. Long**. The unchanged supplementary files are [certificate.json](original/certificate.json), [check.py](original/check.py) and [checked.log](original/checked.log), under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). [NOTICE](NOTICE) describes the adaptations.

Lean formalization and notes by **Khmura Ivan**, with AI assistance from OpenAI ChatGPT, Codex and DeepSeek agents in research, implementation and writing. [Apache-2.0](LICENSE) for our code and [CC BY 4.0](paper/LICENSE.txt) for our text. Third-party terms are preserved.
