[![Lean 4 Kernel Audit](https://github.com/Shinsuke-Hamaji/goldbach-twinprime-proof-lean4/actions/workflows/lean4checker.yml/badge.svg?branch=main)](https://github.com/Shinsuke-Hamaji/goldbach-twinprime-proof-lean4/actions/workflows/lean4checker.yml)
[![Combined Kernel Verification](https://github.com/Shinsuke-Hamaji/goldbach-twinprime-proof-lean4/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/Shinsuke-Hamaji/goldbach-twinprime-proof-lean4/actions/workflows/verify.yml)

> **Kernel & Axiom Audit Summary (`JSP-000008.lean`)**  
> Verified green on `main` (passing audit job: [Run 50531032695 / Job 155917369310](https://github.com/Shinsuke-Hamaji/goldbach-twinprime-proof-lean4/actions/runs/50531032695/job/155917369310)).  
> Standalone Lean 4 formalization with zero `Mathlib` dependencies, zero `sorry`, and zero `admit`. Target theorem: `UniformOneOverPProof.goldbach_iff_all_final_envelopes` (equivalence statement).

<details>
<summary>Axiom audit log (<code>#print axioms</code>)</summary>

```text
'UniformOneOverPProof.twoCcOverTpRatio_le_one' depends on axioms: [propext]
'UniformOneOverPProof.c3OverCcRatio_le_one' depends on axioms: [propext]
'UniformOneOverPProof.sync_all_stages' depends on axioms: [propext, Quot.sound]
'UniformOneOverPProof.equivalence_all_stages' depends on axioms: [propext, Quot.sound]
'UniformOneOverPProof.stage_monotone' depends on axioms: [propext, Quot.sound]
'UniformOneOverPProof.viewer_stages_monotone_chain' depends on axioms: [propext, Quot.sound]
'UniformOneOverPProof.pos_Pp_iff_goldbach_at' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniformOneOverPProof.goldbach_iff_all_final_envelopes' depends on axioms: [propext, Classical.choice, Quot.sound]
