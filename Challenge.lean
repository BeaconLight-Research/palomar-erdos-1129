/-
Copyright 2026 The Formal Conjectures Authors.
Modifications Copyright 2026 Drew Garman / BeaconLight Research.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

The definitions `IsNodeSet`, `lebesgueFunction`, `lebesgueConstant`,
`IsCanonical`, `IsMinimiser` and the theorem statement
`Erdos1129.erdos_1129.variants.three_nodes` are reproduced verbatim from
`google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/1129.lean`, commit
`fd5737c67684dc91279cdb2d54f7627e5e924b3c`, Apache-2.0). All other material
in this repository is licensed under the MIT License; see LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Erdős Problem 1129 — Optimal Canonical Nodes for 3-Point Interpolation

This challenge module states the exact variant
`Erdos1129.erdos_1129.variants.three_nodes` (Bernstein 1931) from
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/1129.lean`,
commit `fd5737c67684dc91279cdb2d54f7627e5e924b3c`), using only Mathlib imports.

*References:*
- S. Bernstein, *Sur la limitation des valeurs d'un polynôme P_n(x) de degré n sur
  tout un segment par ses valeurs en (n+1) points du segment*,
  Izv. Akad. Nauk SSSR **7** (1931), 1025–1050.
- H.-J. Rack and R. Vajda, *Optimal cubic Lagrange interpolation: Extremal node
  systems with minimal Lebesgue constant*, Stud. Univ. Babeş-Bolyai Math. **60** (2015), 151–171.
- Erdős Problems, Problem 1129, https://www.erdosproblems.com/1129.
-/

@[expose] public section

namespace Erdos1129

/-- A node set: $n$ points $-1\le x_1<\dots<x_n\le 1$, written as a strictly increasing map
`Fin n → ℝ` with values in $[-1,1]$. Distinct nodes are needed for the fundamental functions
$l_k$ to be defined (otherwise a division by zero gives a junk value). Ordering the nodes is no
restriction, because everything below is symmetric in the nodes. -/
def IsNodeSet {n : ℕ} (x : Fin n → ℝ) : Prop :=
  StrictMono x ∧ ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1

/-- The Lebesgue function $L_x(t)=\sum_k\lvert l_k(t)\rvert$ of the nodes `x`, where
$l_k(t)=\prod_{i\ne k}\frac{t-x_i}{x_k-x_i}$ is the Lagrange basis polynomial `Lagrange.basis`. -/
noncomputable def lebesgueFunction {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ k, |(Lagrange.basis Finset.univ x k).eval t|

/-- The Lebesgue constant $\Lambda(x)=\max_{t\in[-1,1]}L_x(t)$ of the nodes `x`. For a node set,
$L_x$ is continuous, so the supremum is attained. -/
noncomputable def lebesgueConstant {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  sSup (lebesgueFunction x '' Set.Icc (-1 : ℝ) 1)

/-- A canonical node set: a node set that contains both endpoints $x_1=-1$ and $x_n=1$. It exists
only for $n\ge 2$. -/
def IsCanonical {n : ℕ} (x : Fin n → ℝ) : Prop :=
  IsNodeSet x ∧ (-1 : ℝ) ∈ Set.range x ∧ (1 : ℝ) ∈ Set.range x

/-- `x` is a minimiser: a node set whose Lebesgue constant is at most that of every node set in
$[-1,1]$ with $n$ nodes. -/
def IsMinimiser {n : ℕ} (x : Fin n → ℝ) : Prop :=
  IsNodeSet x ∧ ∀ y : Fin n → ℝ, IsNodeSet y → lebesgueConstant x ≤ lebesgueConstant y

/--
For $n=3$ the canonical minimiser is $-1,0,1$, with $\Lambda=\frac54$ (Bernstein [Be31], see
[RaVa15, Section 2]).
-/
theorem erdos_1129.variants.three_nodes :
    {x : Fin 3 → ℝ | IsCanonical x ∧ IsMinimiser x} = ({![(-1 : ℝ), 0, 1]} : Set (Fin 3 → ℝ)) ∧
      lebesgueConstant (![(-1 : ℝ), 0, 1] : Fin 3 → ℝ) = 5 / 4 := by
  sorry

end Erdos1129
