# A Lean verification of Long's cube-density theorem

[One-page note](paper/LongNote.pdf) · [Formal statements](replay/long_results/Challenge.lean) · [Final proof](replay/long_results/Solution.lean) · [Verification summary](reports/REPORT.json)

Christopher D. Long's [Frankl's conjecture at cube density 3/50, version 2](https://hexagonmath.org/2612.08301v2) (26 December 2026) gives a sufficient density condition. This project formalizes the result and replays the [original numerical certificate](https://hexagonmath.org/src/2612.08301v2) in Lean.

Let F be a finite union-closed family of finite sets whose union has n > 0 points. If

$$
50|F\cup\{\varnothing\}|\ge 3\cdot 2^n,
$$

then some point lies in strictly more than half of F, except when F consists of all unions of blocks of a partition of its union. The empty set is added only for the density test. The result includes a weighted statement. The unrestricted conjecture remains open here.

## What to inspect

1. [Leaf inventory](original/leaves.csv) and [input audit](original/inputs-audit.json). The six tables A, B, C, D, E and G contain 2,573 leaves across 58 ranges. The external input check covers 6,458,598 matrix cells.
2. [Integer proof](Proofs/DynamicProgramming/DPProof.lean) and [first comparison](replay/dp_exact/Challenge.lean). The generator translates the certificate into 512 Lean source blocks, omitted from the archive to save space. Every block has a recorded SHA-256 digest.
3. [JoinFinal.lean](Proofs/Results/JoinFinal.lean) combines the six tables in `Frankl.Literature.LongAudit.section8_sixCovered`. The [second comparison](replay/six_exact/Solution.lean) checks this conjunction.
4. [LongEnd.lean](Proofs/Results/LongEnd.lean) derives the main consequences under that conjunction. The [final comparison](replay/long_results/Solution.lean) supplies the proof of the conjunction to `longMain`, `longMargin` and `longPadding` in `Frankl.Literature`.

## Source map

| Directory | Contents |
| --- | --- |
| [Results](Proofs/Results) | Six-table conjunction, its dependency check and the final theorems |
| [Foundations](Proofs/Foundations) | Union-closed families, preliminary results and certificate definitions |
| [Dynamic programming](Proofs/DynamicProgramming) | Integer bounds, optimality and rounding |
| [Six bits](Proofs/SixBits) | Proof for the first six coordinates |
| [Scaling](Proofs/Scaling) | Passage from integer certificates to real inequalities |
| [Tables](Proofs/Tables) | Table-specific proofs for [A](Proofs/Tables/A), [B](Proofs/Tables/B), [C](Proofs/Tables/C), [D](Proofs/Tables/D), [E](Proofs/Tables/E) and [G](Proofs/Tables/G) |
| [Coverage](Proofs/Coverage) | Rules combining ranges and checking coverage |
| `Proofs/Generated/` | Created locally by [the generator](generate_blocks.py) for the 512 integer proof blocks |

Each source directory has its own Lake library. Module names, imports and proof files are unchanged from [v1.0.0](https://github.com/Vaneyk1973/long-density-lean/releases/tag/v1.0.0). The `LongCertificate` target builds all of them. Use a fresh checkout when switching from the flat layout to avoid keeping old generated blocks at the project root.

## Reproduction

Use a fresh copy on Linux. Python 3.10+ with its standard library suffices to check the shipped hashes, inventory and archived reports. This first step does not run Lean.

```sh
python3 -B audit.py
```

To reconstruct the 512 blocks, run the generator. It checks the input files, recomputes the inventory and input audit, and verifies each generated source against the archived digest. Allow several hundred MiB for generation alone. Existing differing blocks cause a failure.

```sh
python3 -B generate_blocks.py
python3 -B audit.py
```

For compilation use Lean 4.37.1, the [pinned mathlib](https://github.com/leanprover-community/mathlib4/commit/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf), Git and Bash. Generate the blocks before the build. Full compilation and kernel replay are resource intensive.

```sh
lake exe cache get
lake build LongCertificate
```

With functioning bubblewrap, the following script repeats generation and the incremental build, then runs `lake check --paranoid` and `lake comparator --paranoid` for the three comparisons above. Each specification and its solution are compiled separately. Placeholders in the challenge modules specify the targets. Fresh output goes to `.recheck/`.

```sh
bash verify.sh
```

## Verification record and scope

The historical run completed by 29 December 2026. The archive has 619 proof reports and eight comparison reports, including intermediate checks and records of an earlier analytical route. The release script repeats the three central certificate checks. It does not regenerate the entire history or the earlier analytical project. See the [final reports](reports/checks/final) and [earlier configuration](reports/config.json). All six checkers accepted the recorded exports. Permitted axioms were `propext`, `Classical.choice` and `Quot.sound`.

For this distribution, all 512 regenerated blocks and the 966 indexed modules matched their recorded hashes. The three pairs of final wrappers were compiled again against existing dependencies. The full kernel replay is the historical run. Operational fields were removed from the summary. Individual checker receipts are preserved.

Lean verifies the deductions from the formal inputs. The match to Long's JSON is checked externally, and the reading of the paper into Lean statements remains open to review. A successful integrity check alone does not establish a proof. To rebuild the note, run `pdflatex LongNote.tex` twice in `paper/`.

## Attribution

The theorem, certificate and original checker are due to **Christopher D. Long**. The unchanged supplementary files are [certificate.json](original/certificate.json), [check.py](original/check.py) and [checked.log](original/checked.log), under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). [NOTICE](NOTICE) describes the adaptations.

Lean formalization and note by **Khmura Ivan**, with AI assistance from OpenAI ChatGPT, Codex and DeepSeek agents in research, implementation and writing. [Apache-2.0](LICENSE) for our code and [CC BY 4.0](paper/LICENSE.txt) for our text. Third-party terms are preserved.
