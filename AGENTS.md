# Owner scope

- Formalize all stated results of hexagon:2612.02867v1 faithfully.
- Imported existing Lean proof modules must come only from the pinned mathlib revision. Verified project-local proof modules are allowed.
- Owner clarification (reaffirmed December 24, 2026): throughout Steps 3 and 4, consult applicable OpenAI results associated with the author's cited inspiration for mathematical definitions, proof strategies and attributed local adaptations. Verify their exact files, revision, license and actual applicability. Record their use honestly in INSPIRATION.md and local proof comments.
- Do not import or install OpenAI, physicslib or other external proof packages. Mathlib's required transitive tooling is part of the base environment. Do not treat OpenAI results as assumed or imported proof suppliers.
- All locally used proofs must compile against Mathlib and checked local prerequisites, with the native axiom audit. No admitted results, new axioms, circular dependencies, disguised hypotheses or weakened endpoints.
- Main paper result ID EnePaperRiemannHypothesis avoids collision with mathlib's proposition definition. It retains the exact original article statement and source.
- The native TypeScript engine owns inventory, independent endpoint reviews, proof scheduling and closeout.

- Owner direction (December 24, 2026): once strict Step 3 has accepted all 189 statements and all required corrections, commit and push the reviewed Step 3 checkpoint, make the GitHub repository public and verify publication, THEN proceed with Step 4. Do not publish before the Step 3 gate; preserve full local evidence, audit shareable content and do not expose unrelated private data or ephemeral implementation logs. Mathlib is the only authorized external source of verified Lean proofs; use only permitted standard Lean axioms and checked local proofs, no new axioms/admissions. Consult the author's cited OpenAI papers and actual Lean sources for inspiration in mathematical definitions and proofs throughout Step 3 and Step 4, with exact attribution and independent Mathlib-only checking; never import or assume OpenAI proofs.
