Independent review of lana-agents/tate-curves-theta PR #45 at 1301d0020ab0d927036a893b3435c905adf0be83

## Scope
Diff vs origin/main: workflow YAML, 5 scripts, README. No `.lean` file changed (checked with `git diff --stat -- '*.lean'`: empty). No sorry/axiom/native_decide is involved.

## Comparison with iut (82f5ee4)
- `lake-cache-key.sh`: byte-identical to iut. Key = first 12 hex of sha256(lake-manifest.json ++ lean-toolchain).
- `lake-cache-pack.sh`, `lake-cache-publish.sh`: identical apart from the repo name in comments and the release notes.
- `fetch-lake-cache.sh`: differs only in the default repo (`lana-agents/tate-curves-theta`), comments, and dropping iut's `Comparator/$f` special case. That case is irrelevant here, since the library has no Comparator dir. Own-module detection (`TateCurvesTheta/X.lean` exists) is right for the single `lean_lib TateCurvesTheta`.
- `check_root_imports.sh`: adapted to the root `TateCurvesTheta.lean` header. It has 4 header lines and then the imports directly, with no blank line. `head -n 5`, `tail -n +6` and the regex ending in `-/\n\Z` match the actual file (verified). It equals the check in `.orchestra/validation.sh`.
- Workflow: iut's structure, with only comments and the root-import argument adapted. Actions are pinned by sha, identical to iut's.

## Checks
- Manifest: packages are mathlib, plausible, LeanSearchClient, importGraph, proofwidgets, aesop, Qq, batteries, Cli, formal-schemes and continuous-kummer-theory. Pack excludes mathlib and everything in mathlib's own manifest (so the `«»` names are stripped consistently). It packs `.lake/build` of this repo, formal-schemes and continuous-kummer-theory. `.lake/build` includes the trace/hash files.
- Parts: `split -b 1900M` gives <2 GiB parts. xz integrity is checked on extraction.
- Cleanup: keeps the current key plus the 2 newest other `lake-cache-*` releases, and deletes the rest with `--cleanup-tag`. Stale assets are removed.
- Security: top-level `contents: read`. Only `lake-cache-publish` has `contents: write`, and it runs only on main for push/workflow_dispatch. No untrusted input is interpolated into shell. Only `github.sha`, `runner.temp` and `cache-matched-key` appear in `run:`, and none is attacker-controlled. PRs cannot save the cache (save only on main) and cannot publish.
- Default branch is `main`, and the workflow uses `refs/heads/main`. This is correct.
- Existing behaviour: `lake build --wfail` is kept. The old `lean-action` Actions cache is replaced by an explicit `.lake` cache restore/save, as in iut (an intended change, stated in the PR). Push CI is now main-only. Branch pushes are still covered by `pull_request`, but a branch pushed without a PR no longer gets CI. This is the same trade-off as iut, and the PR description mentions it. The lakefile has no test/lint drivers, so setting `test: false` and `lint: false` loses nothing.
- CI on the head (run 50964666514) is all green: build (4m21s), import-order, changes, lake-cache-dry-run, lake-cache-verify. lake-cache-publish is skipped, as expected for a PR.

## Only verifiable after merge
- The dry-run job passed trivially: main has no Actions cache for this manifest yet ("skipping the dry run" notice). Likewise lake-cache-verify printed "no lake-cache release yet; nothing to verify". So the pack, publish and fetch scripts have not been exercised end to end on this repo's real build. Expect the first main build to warm the cache, then publish `lake-cache-<key>`, then verify with `--strict`. A follow-up PR touching the workflow would run the real dry run.
- Whether the `contents: write` token may create releases (repo setting "Workflow permissions") and whether the release-asset sizes are fine. Both are the same as iut, where it worked.
- Minor, non-blocking: the PR description says "Not built locally; relying on CI", which is accurate. The scripts being the same as iut's reviewed ones reduces risk.

## Summary for the manager (use as final PR description)
Ports iut's lake-cache CI (iut PR #41) to tate-curves-theta. Workflow: explicit `.lake` Actions cache (restore everywhere, save only on main, weekly warm build), push CI only on main (PRs via `pull_request`), `lake build --wfail` unchanged, new `import-order`, `changes`, `lake-cache-dry-run`, `lake-cache-publish` (the only job with `contents: write`, main only) and `lake-cache-verify` jobs. Actions are pinned by sha. Scripts: `lake-cache-key/pack/publish.sh`, `fetch-lake-cache.sh` (agents run `scripts/fetch-lake-cache.sh` to download the prebuilt `.lake/build` of this repo, formal-schemes and continuous-kummer-theory; Mathlib comes from `lake exe cache get`), `check_root_imports.sh`. README section "For agents: fast local builds". No Lean code changed. CI green. The pack/publish/fetch path is first exercised after merge, when main builds and publishes the first release.

VERDICT: APPROVE 1301d0020ab0d927036a893b3435c905adf0be83
