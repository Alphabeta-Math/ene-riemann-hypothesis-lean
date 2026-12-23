# Public Step 3 audit snapshot

The original manuscript and its exact version are recorded in Sources/provenance.json. This snapshot is a public projection of the native local workflow at the strict Step 3 gate. Each reviewed Lean endpoint is in translations/<id>.json and its exact UTF-8 type hash is in manifest.json. The reviewed statement is not a theorem proof.

This directory intentionally omits raw agent prompts, ephemeral compiler logs, machine paths and private session identifiers. Native state and complete evidence are preserved by the project owner locally. A matching acceptance receipt hash is evidence of statement review, not proof credit.

Install the pinned Lean toolchain from lean-toolchain, resolve the pinned Mathlib dependency from lake-manifest.json, and run audit/replay-imports.sh to build the registered local imports. The exact reviewed statement expressions and source locators are in the JSON files. Some endpoints use local mathematical definitions that are not imported by the minimal Proofs.lean aggregate. The registered existing proof status is recorded separately in step3.json.

Cited original manuscript: CC BY 4.0. See Sources/provenance.json. Attributed OpenAI design sources: see INSPIRATION.md and LICENSES; none is imported as a proof package. Do not treat any unproved statement or incomplete source interface as verified.

## Subsequent correction

The reviewed statement of [DirectSumsOnASubset](translations/DirectSumsOnASubset.json) was corrected during Step 4, with two fresh independent accepts. See the [correction record](corrections/DirectSumsOnASubset.json). The original checkpoint remains available at its commit. This does not assert a proof of the corrected theorem.
