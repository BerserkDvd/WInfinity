module

public import W1Infinity.Boxes.DegenerateModules
public import W1Infinity.Boxes.VacuumBasis
public import W1Infinity.Boxes.BoxAmplitudes

/-!
# The crystal identity for the degenerate modules and for the vacuum module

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
  `Yangian.BoxModel.IsStates.mul_eq`; `W1Infinity.Boxes.BoxAmplitudes` derives the other identities from it.
  `exists_isStates_skewStates` is the same for a set of boxes `S₀` whose removable boxes all have the weight `-σ₃ψ`.
* `exists_basis_legs_crystal`: `exists_basis_legs` together with the crystal identity, for adding and for removing a
  box.
* `boxPsi_legs_eq_sum`: `ψ_T(u) = 1 + σ₃ ∑_b r_T(h_b)/(u - h_b)`, the sum over the allowed boxes that can be added to
  `T` and the boxes that can be removed.
* `W1Inf.exists_crystal_boxState`: the crystal identity for the basis of plane partitions of the vacuum module, at every
  level.
* `forall_boxWeight_ne_of_generic`, `exists_boxWeight_of_lattice`, `exists_not_label`, `skewStatesEquiv`: all plane
  partitions with the legs `Λ` are labels if and only if `σ₃ψ ∉ ℤε₁ + ℤε₂`.

## Proofs

The basis of `M_Λ` is built in `exists_basis_skewStates` from a system of states of a box model
(`Yangian.BoxModel.exists_isStates`): the configurations are the multisets of the weights of the labels `T`, and the
residue of the box model at the configuration of `T` is `r_T` (`skewModel_res`). The theorem here keeps this system of
states. The field `mul_eq` of the system is the crystal identity, and the formulas for `e_j`, `f_j` in terms of boxes
follow from those in terms of weights, because different boxes that can be added to or removed from `T` have
different weights (`BoxSet.eq_of_boxWeight_eq`). The vacuum module is treated in the same way with the system of states
`W1Inf.VacuumBasis.isStates`.

For the levels: if `σ₃ψ + h_N = 0`, the first box `N'` on the line of `N` outside of the legs has the same weight as
`N`, and the extension by all boxes `≤ N'` outside of the legs contains `N'`. If `σ₃ψ = mε₁ + nε₂`, the box
`(k - m, k - n, k)` with `k = |m| + |n|` has the weight `-σ₃ψ`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA VertexSuperAlgebra W1Inf BoxSet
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

variable {S₀ : BoxSet} {Z P : Multiset K} (hS : S₀.HasDivisor ε₁ ε₂ Z P) {ψ : K}
  (hrem : ∀ b, S₀.IsRemovable b → sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b = 0)
  {M : Type*} [AddCommGroup M] [Module K M] [VertexModule K (W1Inf K ε₁ ε₂ ψ) M]
  (hM : IsIrreducible K (W1Inf K ε₁ ε₂ ψ) M) {ω : ℕ → K} {v : M} (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) (hv0 : v ≠ 0)

include hε hS hrem hM hv hv0 in
/-- **The system of states of the irreducible module of `S₀`**, if all removable boxes of `S₀` have the weight `-σ₃ψ`.
The labels are the multisets of weights of the finite extensions by boxes of other weights; the states are a basis. -/
theorem exists_isStates_skewStates (hω : highestPsi ε₁ ε₂ ψ ω = divisorSeq ε₁ ε₂ ψ Z P) :
    ∃ (x : Multiset K → M) (a c : Multiset K → K → K), x 0 = v ∧
      (skewModel hε hS ψ (A := fun b => sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b ≠ 0) (fun _ => not_not.mp)
        hrem).IsStates (yangianE ε₁ ε₂ ψ M) (yangianF ε₁ ε₂ ψ M) (yangianPsi ε₁ ε₂ ψ M) x a c ∧
      LinearIndependent K (fun T : SkewStates S₀ ε₁ ε₂ ψ => x (T.1.weights ε₁ ε₂)) ∧
      ⊤ ≤ Submodule.span K (Set.range fun T : SkewStates S₀ ε₁ ε₂ ψ => x (T.1.weights ε₁ ε₂)) := by
  classical
  have _ : CharZero K := algebraRat.charZero K
  have hσ := sigma₃_ne_zero_of_independent hε
  let B := skewModel hε hS ψ (A := fun b => sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b ≠ 0) (fun _ => not_not.mp) hrem
  have hadd := skewModel_add hε hS ψ (A := fun b => sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b ≠ 0)
    (fun _ => not_not.mp) hrem
  -- the residues at the allowed boxes are not zero, so the theorem on box models applies
  have hres : ∀ Λ ∈ B.mem, ∀ s ∈ B.add Λ, B.res Λ s ≠ 0 := by
    rintro _ ⟨T, hT, rfl⟩ s hs
    obtain ⟨b, h, -, rfl⟩ := (hadd T s).mp hs
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero hσ) (by rwa [add_comm])) (SkewPartition.residue_ne_zero _ _ _ _ _ _)
  obtain ⟨x, a, c, rfl, hx⟩ := B.exists_isStates (yangian_relations ε₁ ε₂ ψ M) hσ hres hv0
    (fun n => by rw [hv.yangianPsi_apply, hω]) hv.yangianF_apply fun n w hw hf => hv.eq_zero_of_yangianF hv0 hM n hw hf
  have hmem : ∀ T : SkewStates S₀ ε₁ ε₂ ψ, T.1.weights ε₁ ε₂ ∈ B.mem := fun T => ⟨T.1, T.2, rfl⟩
  have hraised := Yangian.BoxModel.raised_eq_span hx.e hx.a_ne_zero
  refine ⟨x, a, c, rfl, hx, ?_, ?_⟩
  · exact (hx.linearIndependent hσ).comp (fun T : SkewStates S₀ ε₁ ε₂ ψ => ⟨T.1.weights ε₁ ε₂, hmem T⟩)
      fun T T' h => Subtype.ext (SkewPartition.weights_injective hε (congrArg Subtype.val h))
  · -- the module is generated by `v`, and the states of level `n` span the vectors `e_{j₁} ⋯ e_{jₙ} v`
    rw [← hM.generated_eq_top hv0, hv.generated_eq_iSup_raised]
    refine iSup_le fun n => ?_
    rw [hraised]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨⟨T, hT, rfl⟩, -⟩, rfl⟩
    exact ⟨⟨T, hT⟩, rfl⟩

variable {Λ : Fin 3 → YoungDiagram}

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
        c T b * a (T.eraseBox hb hr) b = legsResidue ε₁ ε₂ ψ Λ T.1 (boxWeight ε₁ ε₂ b)) := by
  classical
  have _ : CharZero K := algebraRat.charZero K
  let B := legsStatesModel hε ψ Λ
  have hadd := skewModel_add hε ((isUnionOfRows_legs Λ).hasDivisor hε) ψ
    (A := fun b => sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b ≠ 0) (fun _ => not_not.mp)
    fun b hb => (not_isRemovable_legs Λ b hb).elim
  have hrm := skewModel_rem hε ((isUnionOfRows_legs Λ).hasDivisor hε) ψ
    (A := fun b => sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b ≠ 0) (fun _ => not_not.mp)
    fun b hb => (not_isRemovable_legs Λ b hb).elim
  obtain ⟨x, a, c, rfl, hx, hli, hspan⟩ := exists_isStates_legs hε hM hv hv0 hω
  have hmem : ∀ T : SkewStates (legs Λ) ε₁ ε₂ ψ, T.1.weights ε₁ ε₂ ∈ B.mem := fun T => ⟨T.1, T.2, rfl⟩
  have hraised := Yangian.BoxModel.raised_eq_span hx.e hx.a_ne_zero
  -- the weights of `T + b` and `T - b`
  have wi : ∀ (T : SkewStates (legs Λ) ε₁ ε₂ ψ) {b} (hb : T.1.toBoxSet.IsAddable b) (h),
      (T.insertBox hb h).1.weights ε₁ ε₂ = boxWeight ε₁ ε₂ b ::ₘ T.1.weights ε₁ ε₂ := fun T b hb h =>
    SkewPartition.weights_insertBox ε₁ ε₂ hb
  have we : ∀ (T : SkewStates (legs Λ) ε₁ ε₂ ψ) {b} (hb : b ∈ T.1.added) (hr), (T.eraseBox hb hr).1.weights ε₁ ε₂ =
      (T.1.weights ε₁ ε₂).erase (boxWeight ε₁ ε₂ b) := fun T b hb hr => by
    rw [SkewPartition.weights_eraseBox ε₁ ε₂ hr hb, Multiset.erase_cons_head]
    rfl
  have ma : ∀ (T : SkewStates (legs Λ) ε₁ ε₂ ψ) {b} (h : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b ≠ 0)
      (hb : T.1.toBoxSet.IsAddable b), boxWeight ε₁ ε₂ b ∈ B.add (T.1.weights ε₁ ε₂) := fun T b h hb =>
    (hadd T.1 _).mpr ⟨b, h, hb, rfl⟩
  have mr : ∀ (T : SkewStates (legs Λ) ε₁ ε₂ ψ) {b} (hb : b ∈ T.1.added) (hr : T.1.toBoxSet.IsRemovable b),
      boxWeight ε₁ ε₂ b ∈ B.rem (T.1.weights ε₁ ε₂) := fun T b hb hr => (hrm T.1 _).mpr ⟨b, hb, hr, rfl⟩
  -- `c(T, b) ≠ 0`: by the crystal identity for `T - b`, since the residue at `h_b` is not zero
  have hc0 : ∀ W ∈ B.mem, ∀ s ∈ B.rem W, c W s ≠ 0 := fun W hW s hs => by
    have h1 := Yangian.BoxModel.erase_mem hW hs
    have h2 := Yangian.BoxModel.mem_add_erase hW hs
    have h3 := hx.mul_eq _ h1 s h2
    rw [Yangian.BoxModel.cons_erase hW hs] at h3
    obtain ⟨T, -, hTW⟩ := h1
    rw [← hTW] at h2 h3
    obtain ⟨b, h, -, rfl⟩ := (hadd T _).mp h2
    have h4 := legsResidue_ne_zero hε (ψ := ψ) T (s := boxWeight ε₁ ε₂ b) (by rwa [add_comm])
    rw [← legsStatesModel_res hε T] at h4
    exact right_ne_zero_of_mul (by rw [h3]; exact neg_ne_zero.mpr h4)
  refine ⟨.mk hli hspan, fun T b => a (T.1.weights ε₁ ε₂) (boxWeight ε₁ ε₂ b),
    fun T b => c (T.1.weights ε₁ ε₂) (boxWeight ε₁ ε₂ b), fun hT => ?_, fun T n => ?_, fun T j => ?_, fun T j => ?_,
    fun T b h hb => hx.a_ne_zero _ (hmem T) _ (ma T h hb),
    fun T b hb h => hc0 _ (hmem T) _ (mr T hb h), fun h hh T => ?_, fun T b h hb => ?_, fun T b hb hr => ?_⟩ <;>
    simp only [Module.Basis.mk_apply]
  · rfl
  · exact hx.psi _ (hmem T) n
  · rw [hx.e _ (hmem T), sum_eq_finsum_boxes (hadd T.1) fun b b' _ hb _ hb' h =>
      BoxSet.eq_of_boxWeight_eq hε (.inl hb) (.inl hb') h]
    exact finsum_congr fun b => finsum_congr fun h => finsum_congr fun hb =>
      congrArg (_ • x ·) (SkewPartition.weights_insertBox ε₁ ε₂ hb).symm
  · rw [hx.f _ (hmem T), sum_eq_finsum_boxes (hrm T.1) fun b b' _ hb _ hb' h =>
      BoxSet.eq_of_boxWeight_eq hε (.inr hb) (.inr hb') h]
    refine finsum_congr fun b => finsum_congr fun hb => finsum_congr fun h => ?_
    rw [SkewPartition.weights_eraseBox ε₁ ε₂ h hb, Multiset.erase_cons_head]
    rfl
  · refine modeL_zero_of_mem_raised hh T.1.size _ ?_
    rw [hraised]
    exact Submodule.subset_span ⟨_, ⟨hmem T, SkewPartition.card_weights ε₁ ε₂ T.1⟩, rfl⟩
  · -- the crystal identity is the field `mul_eq` of the system of states
    rw [wi T hb h, hx.mul_eq _ (hmem T) _ (ma T h hb), legsStatesModel_res]
  · -- the crystal identity for the removal of a box
    rw [we T hb hr, hx.mul_eq_rem (hmem T) (mr T hb hr), legsStatesModel_res]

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

/-! ### The vacuum module -/

namespace W1Inf

attribute [local instance] VertexModule.adjoint

variable (ψ : K)

include hε in
/-- **The crystal identity for the vacuum module**, for every level: the amplitudes of the basis `boxState` of
`W_{1+∞}` satisfy `a(π,b) c(π+b,b) = -r_π(h_b)` with `r_π(s) = (s + σ₃ψ)/σ₃ · π.residue s`. -/
theorem exists_crystal_boxState : ∃ a c : PlanePartition → Box → K, (∀ π, ∀ b ∈ π.addable, a π b ≠ 0) ∧
    (∀ j π, yangianE ε₁ ε₂ ψ (W1Inf K ε₁ ε₂ ψ) j (boxState hε ψ π) =
      ∑ b ∈ π.addable, (boxWeight ε₁ ε₂ b ^ j * a π b) • boxState hε ψ (π.insertBox b)) ∧
    (∀ j π, yangianF ε₁ ε₂ ψ (W1Inf K ε₁ ε₂ ψ) j (boxState hε ψ π) =
      ∑ b ∈ π.removable, (boxWeight ε₁ ε₂ b ^ j * c π b) • boxState hε ψ (π.eraseBox b)) ∧
    ∀ π b, π.IsAddable b → a π b * c (π.insertBox b) b =
      -((sigma₃ ε₁ ε₂)⁻¹ * (boxWeight ε₁ ε₂ b + sigma₃ ε₁ ε₂ * ψ) * π.residue ε₁ ε₂ (boxWeight ε₁ ε₂ b)) := by
  classical
  obtain ⟨a, c, h⟩ := VacuumBasis.isStates hε ψ
  -- the weights of the boxes that can be added to or removed from `π`
  have hA : ∀ π : PlanePartition,
      (planePartitionModel hε ψ).add (π.weights ε₁ ε₂) = π.addable.image (boxWeight ε₁ ε₂) := fun π => by
    ext s
    simp only [planePartitionModel_add, Finset.mem_image, PlanePartition.mem_addable]
  have hR : ∀ π : PlanePartition,
      (planePartitionModel hε ψ).rem (π.weights ε₁ ε₂) = π.removable.image (boxWeight ε₁ ε₂) := fun π => by
    ext s
    simp only [planePartitionModel_rem, Finset.mem_image, PlanePartition.mem_removable]
  refine ⟨fun π b => a (π.weights ε₁ ε₂) (boxWeight ε₁ ε₂ b), fun π b => c (π.weights ε₁ ε₂) (boxWeight ε₁ ε₂ b),
    fun π b hb => h.a_ne_zero _ (VacuumBasis.weights_mem hε ψ π) _ (hA π ▸ Finset.mem_image_of_mem _ hb),
    fun j π => ?_, fun j π => ?_, fun π b hb => ?_⟩
  · rw [boxState, h.e _ (VacuumBasis.weights_mem hε ψ π), hA,
      Finset.sum_image ((PlanePartition.boxWeight_injOn hε).mono Set.subset_union_left)]
    exact Finset.sum_congr rfl fun b hb => by rw [boxState, (PlanePartition.mem_addable.mp hb).weights_insertBox]
  · rw [boxState, h.f _ (VacuumBasis.weights_mem hε ψ π), hR,
      Finset.sum_image ((PlanePartition.boxWeight_injOn hε).mono Set.subset_union_right)]
    refine Finset.sum_congr rfl fun b hb => ?_
    have e : (π.weights ε₁ ε₂).erase (boxWeight ε₁ ε₂ b) = (π.eraseBox b).weights ε₁ ε₂ := by
      rw [← (PlanePartition.mem_removable.mp hb).cons_weights_eraseBox, Multiset.erase_cons_head]
    rw [e, boxState]
  · -- the crystal identity is the field `mul_eq` of the system of states
    have hm := (planePartitionModel_add hε ψ _ _).mpr ⟨b, hb, rfl⟩
    beta_reduce
    rw [hb.weights_insertBox, h.mul_eq _ (VacuumBasis.weights_mem hε ψ π) _ hm, planePartitionModel_res]

end W1Inf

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
