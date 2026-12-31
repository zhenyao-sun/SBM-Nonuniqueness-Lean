# Pathwise Nonuniqueness among Nonnegative Solutions to the Density SPDE of Super-Brownian Motion in Lean

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25816651.svg)](https://doi.org/10.5281/zenodo.25816651)

This repository contains a Lean formalization of the pathwise nonuniqueness result established in the following paper by Pei-Sen Li and Zhenyao Sun:

> P.-S. Li and Z. Sun, *Pathwise nonuniqueness among nonnegative solutions to the density SPDE of super-Brownian motion*, [arXiv:2612.17220](https://arxiv.org/abs/2612.17220), 2026.

The formalization was developed with substantial assistance from frontier large language models.

## Formalized result

Consider the stochastic partial differential equation

$$
\partial_t u=\frac12\partial_{xx}u+\sqrt{u}\,\dot W,
\qquad x\in\mathbb R,
$$

where $\dot W$ is a space-time white noise.

For the initial condition

$$
u(0,x)=(1-|x|)_+,
$$

there exist two nonnegative predictable mild solutions defined on the same filtered probability space, driven by the same white noise, that are not indistinguishable.

## Lean code

The main theorem, `SBM.nonuniqueness`, is formalized in [`SBM/Nonuniqueness.lean`](SBM/Nonuniqueness.lean). The precise definitions and theorem statement are given in [`SBM/Statement.lean`](SBM/Statement.lean).

The repository specifies its Lean toolchain and exact dependency revisions. To build the project, install [Elan](https://github.com/leanprover/elan) and Git, then run the following command from the repository root:

```sh
lake build
```

To check the main theorem and inspect its axiom dependencies, run:

```sh
check_dir=$(mktemp -d)
check_file="$check_dir/Check.lean"
printf '%s\n' 'import SBM.Nonuniqueness' '#check SBM.nonuniqueness' '#print axioms SBM.nonuniqueness' > "$check_file"
lake env lean "$check_file"
rm "$check_file"
rmdir "$check_dir"
```

The theorem depends only on the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Citation

If you use or build upon the mathematical results, please cite the associated paper. If you use the Lean formalization, please also cite this repository and the relevant version.

> P.-S. Li and Z. Sun, *Pathwise Nonuniqueness among Nonnegative Solutions to the Density SPDE of Super-Brownian Motion in Lean*, version 1.0.0, Zenodo, 2026. [https://doi.org/10.5281/zenodo.25816651](https://doi.org/10.5281/zenodo.25816651).

## License

The Lean code is released under the [MIT License](./LICENSE).
