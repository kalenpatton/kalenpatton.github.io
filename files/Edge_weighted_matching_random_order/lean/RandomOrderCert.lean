import RandomOrderCert.HiddenTarget.Main
import RandomOrderCert.HiddenTarget.Ordered
import RandomOrderCert.Profile.Main
import RandomOrderCert.Profile.Feasible
import RandomOrderCert.Profile.Return

/-!
# Machine-checked parts of "Online matching in random order"

* `HiddenTarget.hidden_target`: Lemma 1.5 (the hidden-target lemma), in full.
* `Profile.R_lt`, `Profile.R_bounds`, `Profile.values`: Proposition D.2(c), the value of the
  explicit profile `μ*` behind the constant `0.5998` of Theorem 1.4.
* `Profile.w_antitone`, …: Proposition D.2(a).

The statements are collected, with fixed names, in `Solution.lean`; `Challenge.lean` holds
the same statements without proofs.  See `README.md` for what is and what is not certified.
-/
