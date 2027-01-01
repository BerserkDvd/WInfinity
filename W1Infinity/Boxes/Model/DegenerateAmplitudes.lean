module

public import W1Infinity.Boxes.Modules.DegenerateModules
public import W1Infinity.Boxes.Model.BoxAmplitudes

import W1Infinity.Boxes.Model.SkewSystems

/-!
# The crystal identity for the degenerate modules

Let `K` be a field that contains `ℚ`, and let `ε₁`, `ε₂` be linearly independent over `ℚ`. `exists_basis_legs` gives
the basis `x_T` of the degenerate module `M_Λ` with `e_j x_T = ∑_b h_bʲ a(T,b) x_{T+b}` and
`f_j x_T = ∑_b h_bʲ c(T,b) x_{T-b}`. The amplitudes satisfy **the crystal identity**

    a(T, b) c(T + b, b) = -r_T(h_b),     σ₃ r_T(s) = Res_{u = s} ψ_T(u),

where `ψ_T(u) = ψ_Λ(u) ∏_{c ∈ T} φ(u - h_c)` is the eigenvalue of `ψ(u)` on `x_T`. Here
`r_T(s) = legsResidue ε₁ ε₂ ψ Λ T s`.

## Main statements

* `legsResidue_ne_zero`: `r_T(s) ≠ 0` unless `s = -σ₃ψ`.
* `exists_isStates_legs`: the system of states of `M_Λ` for the box model `legsStatesModel` (labels: the multisets of
  weights of the finite extensions of the legs without boxes of weight `-σ₃ψ`). The crystal identity is the field
  `Yangian.BoxModel.IsStates.mul_eq`; `W1Infinity.Boxes.Model.BoxAmplitudes` derives the other identities from it.
* `exists_basis_legs_crystal`: `exists_basis_legs` together with the crystal identity, for adding and for removing a
  box.
* `boxPsi_legs_eq_sum`: `ψ_T(u) = 1 + σ₃ ∑_b r_T(h_b)/(u - h_b)`, the sum over the allowed boxes that can be added to
  `T` and the boxes that can be removed.
* `forall_boxWeight_ne_of_generic`, `exists_boxWeight_of_lattice`, `exists_not_label`, `skewStatesEquiv`: all plane
  partitions with the legs `Λ` are labels if and only if `σ₃ψ ∉ ℤε₁ + ℤε₂`.

## Proofs

No box can be removed from the legs. So the statements on `M_Λ` are the case `S₀ = legs Λ` of the theorems
`exists_isStates_skewStates` and `exists_basis_skewStates_crystal`, where all removable boxes of `S₀` have the weight
`-σ₃ψ`. The crystal identity for the vacuum module, at every level, is `W1Inf.exists_crystal_boxState`.

For the levels: if `σ₃ψ + h_N = 0`, the first box `N'` on the line of `N` outside of the legs has the same weight as
`N`, and the extension by all boxes `≤ N'` outside of the legs contains `N'`. If `σ₃ψ = mε₁ + nε₂`, the box
`(k - m, k - n, k)` with `k = |m| + |n|` has the weight `-σ₃ψ`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools VertexSuperAlgebra GeneratingFunctions W1Infinity.W1Inf BoxSet
open VertexModule (IsIrreducible)

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ : K} (hε : LinearIndependent ℚ ![ε₁, ε₂])

/-! ### The box model and the residues of the degenerate modules -/

/-- The zeros of the function of the legs, as weights. -/
abbrev legsZeros (ε₁ ε₂ : K) (Λ : Fin 3 → YoungDiagram) : Multiset K := (rowZeros (legsRows Λ)).map (boxWeight ε₁ ε₂)

/-- The poles of the function of the legs, as weights. -/
abbrev legsPoles (ε₁ ε₂ : K) (Λ : Fin 3 → YoungDiagram) : Multiset K := (rowPoles (legsRows Λ)).map (boxWeight ε₁ ε₂)

/-- **The residue `r_T(s)`** of the degenerate module: `σ₃ r_T(s)` is the residue at `u = s` of the eigenvalue
`ψ_T(u) = ψ_Λ(u) ∏_{c ∈ T} φ(u - h_c)` of `ψ(u)` on the state `x_T`, at the weights `s` of the boxes that can be added
or removed. -/
def legsResidue (ε₁ ε₂ ψ : K) (Λ : Fin 3 → YoungDiagram) (T : SkewPartition (legs Λ)) (s : K) : K :=
  (sigma₃ ε₁ ε₂)⁻¹ * (s + sigma₃ ε₁ ε₂ * ψ) * T.residue ε₁ ε₂ (legsZeros ε₁ ε₂ Λ) (legsPoles ε₁ ε₂ Λ) s

include hε in
/-- The residue vanishes only at the weight `-σ₃ψ`. -/
theorem legsResidue_ne_zero {ψ : K} {Λ : Fin 3 → YoungDiagram} (T : SkewPartition (legs Λ)) {s : K}
    (hs : s + sigma₃ ε₁ ε₂ * ψ ≠ 0) : legsResidue ε₁ ε₂ ψ Λ T s ≠ 0 :=
  mul_ne_zero (mul_ne_zero (inv_ne_zero (sigma₃_ne_zero_of_independent hε)) hs)
    (SkewPartition.residue_ne_zero _ _ _ _ _ _)

/-- **The box model of the degenerate module `M_Λ`**: the boxes of the weight `-σ₃ψ` are not allowed. -/
abbrev legsStatesModel (ψ : K) (Λ : Fin 3 → YoungDiagram) : Yangian.BoxModel ε₁ ε₂ (legsSeq ε₁ ε₂ ψ Λ) :=
  skewModel hε ((isUnionOfRows_legs Λ).hasDivisor hε) ψ
    (A := fun b => sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b ≠ 0) (fun _ => not_not.mp)
    fun b hb => (not_isRemovable_legs Λ b hb).elim

/-- The residues of the box model are the residues `r_T`. -/
theorem legsStatesModel_res {ψ : K} {Λ : Fin 3 → YoungDiagram} (T : SkewPartition (legs Λ)) (s : K) :
    (legsStatesModel hε ψ Λ).res (T.weights ε₁ ε₂) s = legsResidue ε₁ ε₂ ψ Λ T s :=
  skewModel_res hε _ ψ _ _ T s

/-! ### The system of states and the crystal identity -/

section Module

variable {ψ : K} {M : Type*} [AddCommGroup M] [Module K M] [VertexModule K (W1Inf K ε₁ ε₂ ψ) M]
  (hM : IsIrreducible K (W1Inf K ε₁ ε₂ ψ) M) {ω : ℕ → K} {v : M} (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) (hv0 : v ≠ 0)
  {Λ : Fin 3 → YoungDiagram}

include hε hM hv hv0 in
/-- **The system of states of the degenerate module `M_Λ`**, with the crystal identity `IsStates.mul_eq`. -/
theorem exists_isStates_legs (hω : highestPsi ε₁ ε₂ ψ ω = legsSeq ε₁ ε₂ ψ Λ) :
    ∃ (x : Multiset K → M) (a c : Multiset K → K → K), x 0 = v ∧
      (legsStatesModel hε ψ Λ).IsStates (yangianE ε₁ ε₂ ψ M) (yangianF ε₁ ε₂ ψ M) (yangianPsi ε₁ ε₂ ψ M) x a c ∧
      LinearIndependent K (fun T : SkewStates (legs Λ) ε₁ ε₂ ψ => x (T.1.weights ε₁ ε₂)) ∧
      ⊤ ≤ Submodule.span K (Set.range fun T : SkewStates (legs Λ) ε₁ ε₂ ψ => x (T.1.weights ε₁ ε₂)) :=
  exists_isStates_skewStates hε ((isUnionOfRows_legs Λ).hasDivisor hε) (fun b hb => (not_isRemovable_legs Λ b hb).elim)
    hM hv hv0 hω

include hε hM hv hv0 in
/-- **The basis of plane partitions of `M_Λ` with the crystal identity.** The theorem `exists_basis_legs`, and
`a(T,b) c(T+b,b) = -r_T(h_b)`, `c(T,b) a(T-b,b) = r_T(h_b)`. -/
theorem exists_basis_legs_crystal (hω : highestPsi ε₁ ε₂ ψ ω = legsSeq ε₁ ε₂ ψ Λ) :
    ∃ (x : Module.Basis (SkewStates (legs Λ) ε₁ ε₂ ψ) K M) (a c : SkewStates (legs Λ) ε₁ ε₂ ψ → Box → K),
      (∀ hT, x ⟨∅, hT⟩ = v) ∧
      (∀ T n, yangianPsi ε₁ ε₂ ψ M n (x T) =
        Yangian.boxPsi ε₁ ε₂ (legsSeq ε₁ ε₂ ψ Λ) (T.1.weights ε₁ ε₂) n • x T) ∧
      (∀ T j, yangianE ε₁ ε₂ ψ M j (x T) = ∑ᶠ (b : Box) (h : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b ≠ 0)
        (hb : T.1.toBoxSet.IsAddable b), (boxWeight ε₁ ε₂ b ^ j * a T b) • x (T.insertBox hb h)) ∧
      (∀ T j, yangianF ε₁ ε₂ ψ M j (x T) = ∑ᶠ (b : Box) (hb : b ∈ T.1.added) (h : T.1.toBoxSet.IsRemovable b),
        (boxWeight ε₁ ε₂ b ^ j * c T b) • x (T.eraseBox hb h)) ∧
      (∀ T b, sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b ≠ 0 → T.1.toBoxSet.IsAddable b → a T b ≠ 0) ∧
      (∀ T, ∀ b ∈ T.1.added, T.1.toBoxSet.IsRemovable b → c T b ≠ 0) ∧
      (∀ h : K, modeL ε₁ ε₂ ψ M 0 v = h • v → ∀ T, modeL ε₁ ε₂ ψ M 0 (x T) = (h + T.1.size) • x T) ∧
      -- the crystal identity
      (∀ T b (h : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b ≠ 0) (hb : T.1.toBoxSet.IsAddable b),
        a T b * c (T.insertBox hb h) b = -legsResidue ε₁ ε₂ ψ Λ T.1 (boxWeight ε₁ ε₂ b)) ∧
      (∀ T b (hb : b ∈ T.1.added) (hr : T.1.toBoxSet.IsRemovable b),
        c T b * a (T.eraseBox hb hr) b = legsResidue ε₁ ε₂ ψ Λ T.1 (boxWeight ε₁ ε₂ b)) :=
  exists_basis_skewStates_crystal hε ((isUnionOfRows_legs Λ).hasDivisor hε)
    (fun b hb => (not_isRemovable_legs Λ b hb).elim) hM hv hv0 hω

include hε in
omit [Module K M] [VertexModule K (W1Inf K ε₁ ε₂ ψ) M] in
/-- **The meaning of `r_T`**: `ψ_T(u) = 1 + σ₃ ∑_b r_T(h_b)/(u - h_b)`, the sum over the allowed boxes that can be added
to `T` and the boxes that can be removed from `T`; in modes, `ψ_n(T) = ∑_b r_T(h_b) h_bⁿ`. -/
theorem boxPsi_legs_eq_sum (T : SkewStates (legs Λ) ε₁ ε₂ ψ) (n : ℕ) :
    Yangian.boxPsi ε₁ ε₂ (legsSeq ε₁ ε₂ ψ Λ) (T.1.weights ε₁ ε₂) n =
      (∑ᶠ (b : Box) (_ : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b ≠ 0) (_ : T.1.toBoxSet.IsAddable b),
        legsResidue ε₁ ε₂ ψ Λ T.1 (boxWeight ε₁ ε₂ b) * boxWeight ε₁ ε₂ b ^ n) +
      ∑ᶠ (b : Box) (_ : b ∈ T.1.added) (_ : T.1.toBoxSet.IsRemovable b),
        legsResidue ε₁ ε₂ ψ Λ T.1 (boxWeight ε₁ ε₂ b) * boxWeight ε₁ ε₂ b ^ n := by
  have hadd := skewModel_add hε ((isUnionOfRows_legs Λ).hasDivisor hε) ψ
    (A := fun b => sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b ≠ 0) (fun _ => not_not.mp)
    (fun b hb => (not_isRemovable_legs Λ b hb).elim) T.1
  have hrm := skewModel_rem hε ((isUnionOfRows_legs Λ).hasDivisor hε) ψ
    (A := fun b => sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b ≠ 0) (fun _ => not_not.mp)
    (fun b hb => (not_isRemovable_legs Λ b hb).elim) T.1
  -- the expansion of the box model, written as sums over boxes
  rw [(legsStatesModel hε ψ Λ).boxPsi_eq _ ⟨T.1, T.2, rfl⟩ n,
    sum_eq_finsum_boxes (f := fun s => (legsStatesModel hε ψ Λ).res (T.1.weights ε₁ ε₂) s * s ^ n) hadd
      fun b b' _ hb _ hb' h => BoxSet.eq_of_boxWeight_eq hε (.inl hb) (.inl hb') h,
    sum_eq_finsum_boxes (f := fun s => (legsStatesModel hε ψ Λ).res (T.1.weights ε₁ ε₂) s * s ^ n) hrm
      fun b b' _ hb _ hb' h => BoxSet.eq_of_boxWeight_eq hε (.inr hb) (.inr hb') h]
  simp only [legsStatesModel_res]

end Module

/-! ### The levels at which all plane partitions are labels -/

section Levels

variable {ψ : K}

omit [Algebra ℚ K] in
/-- If `σ₃ψ ∉ ℤε₁ + ℤε₂`, no box has the weight `-σ₃ψ`. -/
theorem forall_boxWeight_ne_of_generic (hψ : ∀ m n : ℤ, sigma₃ ε₁ ε₂ * ψ ≠ m * ε₁ + n * ε₂) (b : Box) :
    sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b ≠ 0 := fun h => by
  refine hψ (-((b 0 : ℤ) - b 2)) (-((b 1 : ℤ) - b 2)) ?_
  rw [eq_neg_of_add_eq_zero_left h, boxWeight, eps₃]
  push_cast
  ring

omit [Algebra ℚ K] in
/-- Conversely, if `σ₃ψ = mε₁ + nε₂`, some box has the weight `-σ₃ψ`: the box `(k - m, k - n, k)` for
`k = |m| + |n|`. -/
theorem exists_boxWeight_of_lattice {m n : ℤ} (hψ : sigma₃ ε₁ ε₂ * ψ = m * ε₁ + n * ε₂) :
    ∃ N : Box, sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ N = 0 := by
  refine ⟨![(|m| + |n| - m).toNat, (|m| + |n| - n).toNat, (|m| + |n|).toNat], ?_⟩
  have h1 : (((|m| + |n| - m).toNat : ℕ) : ℤ) = |m| + |n| - m :=
    Int.toNat_of_nonneg (by have := le_abs_self m; have := abs_nonneg n; omega)
  have h2 : (((|m| + |n| - n).toNat : ℕ) : ℤ) = |m| + |n| - n :=
    Int.toNat_of_nonneg (by have := le_abs_self n; have := abs_nonneg m; omega)
  have h3 : (((|m| + |n|).toNat : ℕ) : ℤ) = |m| + |n| :=
    Int.toNat_of_nonneg (by have := abs_nonneg m; have := abs_nonneg n; omega)
  have c1 : (((|m| + |n| - m).toNat : ℕ) : K) = ((|m| + |n| - m : ℤ) : K) := by rw [← h1]; norm_cast
  have c2 : (((|m| + |n| - n).toNat : ℕ) : K) = ((|m| + |n| - n : ℤ) : K) := by rw [← h2]; norm_cast
  have c3 : (((|m| + |n|).toNat : ℕ) : K) = ((|m| + |n| : ℤ) : K) := by rw [← h3]; norm_cast
  simp only [boxWeight, eps₃, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, c1, c2, c3, hψ]
  push_cast
  ring

include hε in
/-- If `σ₃ψ + h_N = 0` for a box `N`, some plane partition with the legs `Λ` is not a label: the extension by all
boxes `≤ N'` outside of the legs, where `N'` is the first box on the line of `N` outside of the legs. -/
theorem exists_not_label (Λ : Fin 3 → YoungDiagram) {N : Box} (hN : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ N = 0) :
    ∃ T : SkewPartition (legs Λ), ¬∀ b ∈ T.added, sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b ≠ 0 := by
  classical
  set N' := (legs Λ).firstOutside N
  have hN' : N' ∉ (legs Λ).boxes := (legs Λ).firstOutside_notMem N
  let T : SkewPartition (legs Λ) :=
    ⟨(Finset.Iic N').filter (· ∉ (legs Λ).boxes), fun c d hdc hc => by
      rcases hc with hc | hc
      · exact .inl ((legs Λ).isLowerSet hdc hc)
      · by_cases hd : d ∈ (legs Λ).boxes
        · exact .inl hd
        · obtain ⟨h1, -⟩ := Finset.mem_filter.mp hc
          exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (hdc.trans (Finset.mem_Iic.mp h1)), hd⟩),
      fun b hb => (Finset.mem_filter.mp hb).2⟩
  refine ⟨T, fun h => h N' (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr le_rfl, hN'⟩) ?_⟩
  -- `N'` lies on the line of `N`, so it has the same weight
  rw [(boxWeight_eq_iff hε).mpr ⟨_, (legs Λ).coe_firstOutside N⟩, hN]

/-- At the generic levels the labels are all finite extensions. -/
def skewStatesEquiv (S₀ : BoxSet) (hψ : ∀ b : Box, sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b ≠ 0) :
    SkewStates S₀ ε₁ ε₂ ψ ≃ SkewPartition S₀ :=
  Equiv.subtypeUnivEquiv fun _ b _ => hψ b

end Levels

end W1Infinity
