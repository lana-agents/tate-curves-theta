# Triage of open PRs in lana-agents/tate-curves-theta (main = d1fba94)

| PR | title (short) | class | reason / superseding ref | size | clean merge? | stack |
|---|---|---|---|---|---|---|
| #41 | Y as two-sided Laurent series on annulus (CoordinateAnnulusLaurentY) | SUPERSEDED | `TateCurve/CoordinateAnnulusLaurentY.lean` with `YLaurentCoeff`, `Y_hasSum_laurent` is already on main (landed with the DefectLaurentRepr step, `8e5674b` / #43, later copyright-header commit `2c22b5a`). | +383, 2 files | no (conflict in root `TateCurvesTheta.lean`; the file itself already exists on main) | none (independent) |
| #39 | theta = thetaProd reduced to Durfee identity | SUPERSEDED | `Theta/Normalization.lean` (`8207da6`, #38) has `const_eq_thetaProdLaurentCoeff_zero`, `theta_eq_thetaProd_of_durfee`. `Theta/Durfee.lean` on main (`3bfb0d0`, #44) proves the Durfee identity itself, so `theta = thetaProd` is unconditional. This PR's `Durfee.lean` add/add-conflicts with main's. | +138, 2 files | no (add/add conflict on `Theta/Durfee.lean`) | none |
| #20 | ultrametric maximum-modulus / dominant-term for tsum | SUPERSEDED | `IsUltrametricDist.norm_tsum_eq_of_dominant` is on main in `Analysis/UltrametricSum.lean` (`bd50781`, #19). It is used by `Analysis/MaxTerm.lean` (`d0adbd9`) and `StrassmannSphere.lean`. | +111, 2 files | no (root-file conflict; the lemma is a duplicate) | none |

No PR is VALUABLE, OBSOLETE or UNSURE. There are no stacks: each PR is based on an old `main` commit and touches only its own new file plus the root import list.

## VALUABLE PRs in landing order
None. All three can be closed as SUPERSEDED.
