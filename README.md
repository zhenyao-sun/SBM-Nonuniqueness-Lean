# Nonuniqueness for the one-dimensional stochastic heat equation

This Lean 4 project formalizes failure of pathwise uniqueness for the stochastic heat equation on the real line with diffusion coefficient (1/2), square-root noise, and no immigration. The theorem `SBM.nonuniqueness` in [`SBM/Nonuniqueness.lean`](SBM/Nonuniqueness.lean) constructs two nonnegative predictable mild solutions from the tent profile `f(x) = max(1 - |x|, 0)`. They share a filtered probability space, white noise, and Walsh integral, and are not indistinguishable.

The theorem has no additional hypotheses. The solution definition specifies tempered paths, finite weighted supremum moments, and the mild stochastic convolution. The statement and these conventions are in [`SBM/Statement.lean`](SBM/Statement.lean).

## Build and check the theorem

Install [Elan](https://github.com/leanprover/elan) and Git, then run these commands from the repository root. Elan selects Lean 4.24.0 from `lean-toolchain`, and Lake resolves the exact dependency revisions recorded in `lake-manifest.json`. A fresh build needs access to fetch the dependencies.

```sh
lake env lean --version
lake build

check_dir=$(mktemp -d)
check_file="$check_dir/Check.lean"
printf '%s\n' 'import SBM.Nonuniqueness' '#check SBM.nonuniqueness' '#print axioms SBM.nonuniqueness' > "$check_file"
lake env lean "$check_file"
rm "$check_file"
rmdir "$check_dir"
```

The default Lake target builds the library exported by `SBM.lean`. Run `lake build +SBM.PointMassHeatPositiveBonusComparison` to build the supplemental module. The theorem depends on the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.
