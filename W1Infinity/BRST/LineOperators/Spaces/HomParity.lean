module

public import W1Infinity.BRST.CosetEven
public import W1Infinity.BRST.Representations.GlMorphisms
public import W1Infinity.BRST.LineOperators.Spaces.MatterGraded

import Mathlib.Algebra.CharP.Algebra

/-!
# Parities of homomorphisms from a representation to a module of the currents

Let `X` be currents of `𝔤𝔩(M|L)` in a vertex superalgebra `A`. The charge of a vector is its eigenvalue for the zero
mode of `∑_{p(i) odd} X(E_ii)` (`oddCharge X`). In the matter algebras the parity of a vector is the parity of its
charge (`CosetEven`). This file shows that in the matter modules of balanced representations, for example of irreducible
representations, this is true up to a constant.

* `HasChargeParity X N c`: every vector of `N` is a sum of homogeneous eigenvectors of the charge, whose eigenvalues are
  integers, and the parity of an eigenvector is the parity of the eigenvalue plus `c`.
* `HasChargeParity.homSpace`: let `σ` be a representation of `𝔤𝔩(M|L)` such that the parity of a basis vector is the
  parity of its odd charge plus `q` (`GlRep.IsBalanced`). Then for all homomorphisms `Φ` from `σ` to `N` the vector
  `Φ(j)` has the parity `|j| + q + c`. So the constant does not depend on `Φ` and `j`. This is the assumption of
  `homTensorEquiv`.
* `matterModule_hasChargeParity`: the matter module `V^Ψ_ρ ⊗ Sb` has this property, if `ρ` is balanced.
* `exists_matterLine_parity`: the conclusion for the line space `matterLine Ψ ρ σ`, if `ρ` and `σ` are balanced.
  Irreducible representations are balanced (`GlRep.IsIrreducible.isBalanced`).

*Proof.* The zero mode of the charge is a derivation of all products. So the products of a vector of the matter algebra
and of a vector with the property for the constant `c` have the property for the constant `c`, and it is enough to check
the letters `m_j`. Their charge is the odd charge of the basis vector `j` of `ρ`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.VOA.CosetInvariants VertexSuperAlgebra LinearOPE
open W1Infinity.Algebra hiding invFact
open Cohomology (Currents Form)
open Cohomology.GlSuper (gl)
open GlRep (weightParity)

/-! ### Vectors whose parity is the parity of their charge, up to a constant -/

section Charged

variable {R W : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W] {N : W}
  {c : Parity}

variable (R) in
/-- The homogeneous eigenvectors of `N₍₀₎` whose eigenvalue is an integer `n` and whose parity is `c` plus the parity of
`n`. -/
def shiftedChargedSet (c : Parity) (N : W) : Set W :=
  {x | ∃ n : ℤ, proj (𝕜 := R) (c + intPar n) x = x ∧ prod (𝕜 := R) 0 N x = (n : R) • x}

variable (hN : proj (𝕜 := R) Parity.even N = N)
include hN

/-- The products of a vector whose parity is the parity of its charge and of a vector for which this is true up to the
constant `c`. -/
private theorem prod_mem_shiftedCharged {x y : W} (hx : x ∈ Submodule.span R (chargedSet R N))
    (hy : y ∈ Submodule.span R (shiftedChargedSet R c N)) (m : ℤ) :
    prod (𝕜 := R) m x y ∈ Submodule.span R (shiftedChargedSet R c N) := by
  refine LinearMap.BilinMap.apply_apply_mem_of_mem_span _ _ _ (prod (𝕜 := R) m) ?_ x y hx hy
  rintro x ⟨a, ha, ha'⟩ y ⟨b, hb, hb'⟩
  refine Submodule.subset_span ⟨a + b, ?_, ?_⟩
  · have h : c + intPar (a + b) = intPar a + (c + intPar b) := by
      rw [intPar_add, ← Parity.add_assoc, ← Parity.add_assoc, Parity.add_comm c]
    rw [h]
    exact isHomog_prod _ ha hb
  · rw [prod_zero_deriv (𝕜 := R) y m hN ha, Parity.koszulSign_even_left, one_smul, ha', hb', map_smul, map_smul,
      LinearMap.smul_apply, Int.cast_add, add_smul]

/-- An eigenvector of the charge is homogeneous: its parity is `c` plus the parity of the eigenvalue. -/
private theorem homog_of_shiftedCharged {w : W} (hw : w ∈ Submodule.span R (shiftedChargedSet R c N)) {n : ℤ}
    (h : prod (𝕜 := R) 0 N w = (n : R) • w) : proj (𝕜 := R) (c + intPar n) w = w := by
  have hne : ∀ q : Parity, Parity.odd + q ≠ q := fun q => by cases q <;> decide
  -- the part of the other parity is a combination of eigenvectors with other eigenvalues
  have h1 : proj (𝕜 := R) (Parity.odd + (c + intPar n)) w ∈
      Submodule.span R {x : W | ∃ m : ℤ, m ≠ n ∧ prod (𝕜 := R) 0 N x = (m : R) • x} := by
    clear h
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m, hm, hm'⟩ := hx
      by_cases h : Parity.odd + (c + intPar n) = c + intPar m
      · rw [h, hm]
        exact Submodule.subset_span ⟨m, fun e => hne (c + intPar n) (by rw [h, e]), hm'⟩
      · rw [proj_eq_zero_of_homog h hm]
        exact zero_mem _
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  -- and it has the eigenvalue `n`, so it vanishes
  have h2 : proj (𝕜 := R) (Parity.odd + (c + intPar n)) w = 0 := by
    refine eq_zero_of_eigen (f := prod (𝕜 := R) 0 N) (c := (n : R)) ?_ h1 ?_
    · rintro x ⟨m, hm, hx⟩
      exact ⟨m, by rw [← Int.cast_sub]; exact LinearOPE.isUnit_intCast (sub_ne_zero.mpr hm.symm), hx⟩
    · rw [Cohomology.zeroMode_proj hN, Parity.even_add, h, map_smul]
  have h3 : ∀ q : Parity, proj (𝕜 := R) q w + proj (𝕜 := R) (Parity.odd + q) w = w := fun q => by
    cases q
    · exact proj_add w
    · exact (add_comm _ _).trans (proj_add w)
  have h4 := h3 (c + intPar n)
  rwa [h2, add_zero] at h4

end Charged

/-- The parity of the odd charge of a weight. -/
private theorem intPar_sum_oddDeg {I : Type*} [Fintype I] (p : I → Parity) (w : I → ℤ) :
    intPar (∑ i, oddDeg (p i) * w i) = weightParity p w := by
  have h : ∀ i, oddDeg (p i) * w i = if p i = .odd then w i else 0 := fun i => by cases p i <;> simp [oddDeg]
  simp only [h]
  rfl

/-! ### Subspaces of a module of the currents -/

section Currents

variable {K : Type*} [Field K] [Algebra ℚ K] {I J : Type*} [Fintype I] [DecidableEq I] {p : I → Parity}
  {κ : Form (gl K p)} {A : Type*} [AddCommGroup A] [Module K A] [VertexSuperAlgebra K A]

/-- **The parity of the vectors of `N` is the parity of their charge plus `c`**: every vector of `N` is a sum of
homogeneous eigenvectors of the charge `∑_{p(i) odd} X(E_ii)₍₀₎`, whose eigenvalues are integers `n`, and the parity of
such an eigenvector is `c` plus the parity of `n`. -/
def HasChargeParity (X : Currents κ A) (N : Submodule K A) (c : Parity) : Prop :=
  N ≤ Submodule.span K (shiftedChargedSet K c (oddCharge X))

variable {X : Currents κ A} {N : Submodule K A} {c : Parity}

/-- **The parity of the vectors of a homomorphism.** Let the parity of the vectors of `N` be the parity of their charge
plus `c`, and let the parity of the basis vectors of `σ` be the parity of their odd charge plus `q`. Then for every
homomorphism `Φ` from `σ` to `N` the vector `Φ(j)` has the parity `|j| + q + c`. -/
theorem HasChargeParity.homSpace (h : HasChargeParity X N c) {σ : GlRep K p J} {q : Parity}
    (hσ : ∀ j, σ.par j = q + weightParity p (σ.wt j)) {Φ : J → A} (hΦ : Φ ∈ homSpace X N σ) (j : J) :
    proj (𝕜 := K) (σ.par j + (q + c)) (Φ j) = Φ j := by
  have h1 : prod (𝕜 := K) 0 (oddCharge X) (Φ j) = ((∑ i, oddDeg (p i) * σ.wt j i : ℤ) : K) • Φ j := by
    have h2 : ∀ i, prod (𝕜 := K) 0 (X.X (i, i)) (Φ j) = (σ.wt j i : K) • Φ j := fun i => by
      rw [homSpace_zero hΦ, σ.act_diag, Finsupp.linearCombination_single]
    simp only [oddCharge_apply, h2, smul_smul, ← Finset.sum_smul, ← Int.cast_mul, ← Int.cast_sum]
  have h2 := homog_of_shiftedCharged (oddCharge_even X) (h (hΦ.1 j)) h1
  rw [intPar_sum_oddDeg] at h2
  have h3 : ∀ a b c : Parity, a + b + (a + c) = c + b := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  rwa [hσ, h3]

/-- **All vectors `Φ(j)` have the parity `|j| + c` with one constant `c`**, if the parity of the vectors of `N` is the
parity of their charge up to a constant, and `σ` is balanced. -/
theorem HasChargeParity.exists_parity (h : HasChargeParity X N c) {σ : GlRep K p J} (hσ : σ.IsBalanced) :
    ∃ c', ∀ Φ ∈ BRST.homSpace X N σ, ∀ j, proj (𝕜 := K) (σ.par j + c') (Φ j) = Φ j := by
  obtain ⟨q, hq⟩ := hσ
  exact ⟨q + c, fun Φ hΦ j => h.homSpace hq hΦ j⟩

/-- Transport along a homomorphism: a homomorphism that maps the currents to the currents maps vectors whose parity
is the parity of their charge to such vectors. -/
private theorem map_mem_charged {A₀ : Type*} [AddCommGroup A₀] [Module K A₀] [VertexSuperAlgebra K A₀]
    (X₀ : Currents κ A₀) (f : VertexAlgHom K A₀ A) {a : A₀} (ha : a ∈ Submodule.span K (chargedSet K (oddCharge X₀))) :
    f a ∈ Submodule.span K (chargedSet K (oddCharge (X₀.map f))) := by
  have hf : f (oddCharge X₀) = oddCharge (X₀.map f) := by
    simp only [oddCharge, map_sum, map_smul]
    rfl
  refine (Submodule.span_le (p := (Submodule.span K (chargedSet K (oddCharge (X₀.map f)))).comap f.toLinearMap)).mpr
    ?_ ha
  rintro x ⟨n, hn, hx⟩
  refine Submodule.subset_span ⟨n, (f.map_proj _ x).symm.trans (congrArg f hn), ?_⟩
  change prod (𝕜 := K) 0 (oddCharge (X₀.map f)) (f x) = (n : K) • f x
  rw [← hf, ← f.map_prod, hx, map_smul]

end Currents

/-! ### The matter module for `N = M` -/

section Matter

variable {K : Type*} [Field K] [Algebra ℚ K] {I J J' : Type*} [Fintype I] [DecidableEq I] {p : I → Parity} {Ψ : K}
  {ρ : GlRep K p J}

/-- **In the matter module `V^Ψ_ρ ⊗ Sb` the parity of a vector is the parity of its charge up to a constant**, if the
parity of the basis vectors of `ρ` is the parity of their odd charge up to the same constant. -/
theorem matterModule_hasChargeParity {c : Parity} (hρ : ∀ j, ρ.par j = c + weightParity p (ρ.wt j)) :
    HasChargeParity (matterExtCurrents Ψ ρ) (matterModule Ψ ρ) c := by
  refine matterModule_le (fun j => Submodule.subset_span ⟨∑ i, oddDeg (p i) * ρ.wt j i, ?_, ?_⟩) fun a n v hv =>
    prod_mem_shiftedCharged (oddCharge_even _) (map_mem_charged (matterCurrents p Ψ) (matterIncl Ψ ρ)
      (matter_charged p Ψ a)) hv n
  · -- the parity of the letter
    rw [intPar_sum_oddDeg, ← hρ]
    exact ((tensorInlHom (𝕜 := K) (W := Pairs K p)).map_proj (ρ.par j) _).symm.trans
      (congrArg _ (letterVec_homog (ρ.letters (Ψ - sdim K p) 1) j))
  · -- the charge of the letter
    simp only [oddCharge_apply, matterExtCurrents_letter, smul_smul, ← Finset.sum_smul, ← Int.cast_mul, ← Int.cast_sum]

/-- **The parity of the homomorphisms in the line space for `N = M`**: if `ρ` and `σ` are balanced, for example
irreducible, then there is a constant `c` such that for all elements `Φ` of the line space the vector `Φ(j)` has the
parity `|j| + c`. -/
theorem exists_matterLine_parity (hρ : ρ.IsBalanced) {σ : GlRep K p J'} (hσ : σ.IsBalanced) :
    ∃ c, ∀ Φ ∈ matterLine Ψ ρ σ, ∀ j, proj (𝕜 := K) (σ.par j + c) (Φ j) = Φ j := by
  obtain ⟨c, hc⟩ := hρ
  exact (matterModule_hasChargeParity hc).exists_parity hσ

end Matter

end W1Infinity.BRST
