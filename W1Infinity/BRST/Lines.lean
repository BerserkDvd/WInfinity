module

public import W1Infinity.BRST.Fields
public import W1Infinity.BRST.Weights

/-!
# Free fields for the limit of large level

The upper bound for the size of the cosets comes from the limit `Ψ → ∞`. This file defines the free field algebras
that occur in it, and the invariants in them. Let `p` be the parities of a finite set `I` of indices, `N` of them even
and `L` odd. The fields `y_a = inr a`, `x_a = inl a` are pairs of symplectic bosons or fermions with
`x_a(z)y_b(w) ~ δ_ab/(z-w)`. The zero modes of the bilinears `y_a x_b` are the action of `𝔤𝔩(N|L)`. A vector is called
invariant if they annihilate it.

The algebras:

* `heisOPE κ`: commuting currents `h_j` with `h_j(z)h_j(w) ~ κ_j/(z-w)²`.
* `heisPairOPE κ p`: commuting currents `c_j` of the levels `κ_j` and the pairs `y_a`, `x_a`. The next list is a special
  case.
* `linesOPE p κ`: for every index `a` one current `h_a` of the level `±κ` (`+` for even indices) and the pair `y_a`,
  `x_a`. The fields of one index `a` are called a *line*. There is a homomorphism from `W_{1+∞}` to this algebra
  (`LevelLimit.isRealization_lines`).

The invariants:

* `pairInv p`: the invariant vectors in the algebra of the pairs.
* `heisPairInv κ p n`: the invariant vectors in the algebra of `heisPairOPE κ p` that are formed with the `c_j`, the
  `y_a` and the `n`-th derivatives of the `x_a`.

The last section contains the conformal weights in the algebra `V^Ψ(𝔤𝔩(N|L)) ⊗ Sb` of the case `N = M`
(`matterWeight`, `matterWt`). Weights are counted in units of `1/2`, so the vectors of `matterWt p Ψ n` have the
conformal weight `n/2`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open scoped TensorProduct

variable {R : Type*} [CommRing R]

/-! ### Currents and pairs -/

section Data

variable {J I : Type*} [DecidableEq J] [DecidableEq I]

/-- Commuting currents `h_j` of the levels `κ_j`. -/
def heisOPE (κ : J → R) : LinearOPE R J where
  par _ := Parity.even
  lin _ _ := 0
  simple _ _ := 0
  double a b := if a = b then κ a else 0
  lin_par _ _ _ h := by simp at h
  simple_par _ _ _ := rfl
  double_par _ _ h := by simp at h

/-- Commuting currents `c_j` of the levels `κ_j`, and the pairs `y_a`, `x_a`. -/
abbrev heisPairOPE (κ : J → R) (p : I → Parity) : LinearOPE R (J ⊕ (I ⊕ I)) := (heisOPE κ).sum (pairOPE R p)

/-- For every index `a` a current `h_a` of the level `±κ` (`+` for even indices) and the pair `y_a`, `x_a`. -/
def linesOPE (p : I → Parity) (κ : R) : LinearOPE R (I ⊕ (I ⊕ I)) :=
  (heisOPE fun a => sgn R (p a) * κ).sum (pairOPE R p)

/-- All currents have the weight one, which is the number `2` in units of `1/2`. -/
def heisWeight (κ : J → R) : Weight (heisOPE κ) where
  scale := 2
  wt _ := 2
  lin _ _ _ _ := rfl
  simple _ _ _ := rfl
  double _ _ h := absurd rfl h

end Data

variable [Algebra ℚ R]

/-! ### Invariants -/

section Invariants

variable {J I : Type*} [DecidableEq J] [DecidableEq I]

variable (R) in
/-- The invariant vectors in the algebra of the pairs: they are annihilated by the zero modes of all bilinears
`y_a x_b`. -/
def pairInv (p : I → Parity) : Submodule R (Pairs R p) :=
  ⨅ x : I × I, LinearMap.ker (prod (𝕜 := R) 0 (bilinear R (Voa.gen (pairOPE R p)) x))

/-- A vector belongs to `pairInv` if and only if the zero modes of all bilinears `y_a x_b` annihilate it. -/
theorem mem_pairInv {p : I → Parity} {v : Pairs R p} :
    v ∈ pairInv R p ↔ ∀ x, prod (𝕜 := R) 0 (bilinear R (Voa.gen (pairOPE R p)) x) v = 0 := by
  simp [pairInv, Submodule.mem_iInf]

/-- **Invariants with derivatives.** The vectors that are formed with the letters `c_j₍₋ₘ₎`, `y_a₍₋ₘ₎`, `m ≥ 1`, and
`x_a₍₋ₘ₎`, `m ≥ n + 1`, and that are annihilated by the zero modes of all bilinears `y_a x_b`. The letters `x_a₍₋ₘ₎`,
`m ≥ n + 1`, are the creation operators of the field `∂ⁿx_a`. -/
def heisPairInv (κ : J → R) (p : I → Parity) (n : ℕ) : Submodule R (heisPairOPE κ p).Voa :=
  Submodule.span R {v | ∃ l : List ((J ⊕ (I ⊕ I)) × ℤ),
      (∀ c ∈ l, c.2 < 0 ∧ ∀ a, c.1 = .inr (.inl a) → c.2 < -n) ∧ v = Voa.word (heisPairOPE κ p) l} ⊓
    ⨅ x : I × I, LinearMap.ker (prod (𝕜 := R) 0 (bilinear R (fun a => Voa.gen (heisPairOPE κ p) (.inr a)) x))

end Invariants

/-! ### Conformal weights in the algebra of the case `N = M` -/

section Weights

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I]

/-- The weights of the generators of `V^Ψ(𝔤𝔩(N|L)) ⊗ Sb`: the currents of `𝔤𝔩(N|L)` have the weight one, and the
pairs the weight `1/2`. -/
def matterWeight (p : I → Parity) (Ψ : K) : Weight ((glOPE p (Ψ - sdim K p) 1).sum (pairOPE K p)) :=
  (glWeight p _ _).sum (pairWeight p) rfl

/-- The vectors of the conformal weight `n/2` in `V^Ψ(𝔤𝔩(N|L)) ⊗ Sb`. -/
def matterWt (p : I → Parity) (Ψ : K) (n : ℕ) : Submodule K (Matter p Ψ) :=
  ((matterWeight p Ψ).wtSpace n).map (tensorEquiv (glOPE p (Ψ - sdim K p) 1) (pairOPE K p)).toLinearMap

/-- The weight of a product `x₍ₙ₎y` in `V^Ψ(𝔤𝔩(N|L)) ⊗ Sb`. -/
theorem prod_mem_matterWt {p : I → Parity} {Ψ : K} {a b c : ℕ} {n : ℤ} {x y : Matter p Ψ} (hx : x ∈ matterWt p Ψ a)
    (hy : y ∈ matterWt p Ψ b) (hc : (c : ℤ) = a + b - 2 * (n + 1)) :
    prod (𝕜 := K) n x y ∈ matterWt p Ψ c := by
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨y, hy, rfl⟩ := hy
  refine ⟨prod (𝕜 := K) n x y, (matterWeight p Ψ).prod_mem_wtSpace hx hy hc, ?_⟩
  exact (toTensor _ _).map_prod n x y

/-- A product in `V^Ψ(𝔤𝔩(N|L)) ⊗ Sb` whose weight would be negative vanishes. -/
theorem prod_eq_zero_of_matterWt {p : I → Parity} {Ψ : K} {a b : ℕ} {n : ℤ} {x y : Matter p Ψ}
    (hx : x ∈ matterWt p Ψ a) (hy : y ∈ matterWt p Ψ b) (hc : (a : ℤ) + b < 2 * (n + 1)) :
    prod (𝕜 := K) n x y = 0 := by
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨y, hy, rfl⟩ := hy
  have h := (matterWeight p Ψ).prod_eq_zero_of_lt (n := n) hx hy hc
  have e := (toTensor (glOPE p (Ψ - sdim K p) 1) (pairOPE K p)).map_prod n x y
  rw [h, map_zero] at e
  exact e.symm

end Weights

end W1Infinity.BRST
