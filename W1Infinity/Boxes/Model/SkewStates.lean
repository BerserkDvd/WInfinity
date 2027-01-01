module

public import W1Infinity.Boxes.Model.SkewModel
public import W1Infinity.Yangian.HighestWeight.IrreducibleModule

import Mathlib.Algebra.CharP.Algebra
import W1Infinity.Boxes.Legs.Legs
import W1Infinity.Boxes.Model.SkewSystems
import W1Infinity.Yangian.HighestWeight.SingularVectors

/-!
# Irreducible modules with a basis of boxes

Let `K` be a field that contains `ℚ`, and let `ε₁`, `ε₂` be linearly independent over `ℚ`. Let `S₀` be a set of boxes
with the function `ψ(u)` (`BoxSet.HasDivisor`), and suppose that every box that can be removed from `S₀` has the
weight `-σ₃ψ`.

* `exists_basis_skewStates`: let `M` be an irreducible module of `W_{1+∞}` of level `ψ` with a highest weight vector
  `v ≠ 0` on which `ψ(u)` acts by the function of `S₀`. Then `M` has a basis `x_T`, labelled by the finite extensions
  `T` of `S₀` that contain no box `b ∉ S₀` with `σ₃ψ + h_b = 0` (`SkewStates`). Here `x_∅ = v`. The `x_T` are joint
  eigenvectors of the `ψ_n`, and

      e_j x_T = ∑_b h_bʲ a(T,b) x_{T+b},      f_j x_T = ∑_b h_bʲ c(T,b) x_{T-b}

  with numbers `a(T,b)`, `c(T,b)` that are different from zero. The sums are over the boxes that can be added to `T` and
  removed from `T` without leaving the set of the labels. `L₀` acts on `x_T` by `h + |T|`, where `L₀v = hv`.
* `exists_basis_skewStates_crystal`: the same with **the crystal identity** `a(T,b) c(T+b,b) = -r_T(h_b)`, where
  `σ₃ r_T(s)` is the residue at `u = s` of the eigenvalue of `ψ(u)` on `x_T`.
* `finrank_eigenspace_skewStates`: **the character.** The dimension of the eigenspace of `L₀` for `h + n` is the number
  of the labels with `n` boxes. This number is finite (`SkewPartition.finite_size`).
* `SkewPartition.forall_added_iff`: if `σ₃ψ + h_N = 0` for a box `N`, then the condition on `T` says that `S₀ ∪ T` does
  not contain the first box on the line of `N` that does not belong to `S₀` (`BoxSet.firstOutside`). If one of the
  coordinates of `N` is zero and `N` does not belong to `S₀`, this is the box `N` itself
  (`BoxSet.firstOutside_eq_self`).

An irreducible module has no singular vectors besides the multiples of `v` (`IsHighestWeight.eq_zero_of_yangianF`), and
the residues at the boxes that can be added are not zero. So the theorem on box models
(`Yangian.BoxModel.exists_isStates`) for the model `skewModel` gives a system of states
(`exists_isStates_skewStates`). The formulas for `e_j` and `f_j` and the crystal identity hold for every system of
states of this model (`W1Infinity.Boxes.Model.SkewSystems`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools VertexSuperAlgebra GeneratingFunctions W1Infinity.W1Inf
open VertexModule (IsIrreducible)

/-! ### The first box outside of a set -/

namespace BoxSet

variable (S : BoxSet) (b : Box)

/-- The first box on the line of `b` in the direction `(1,1,1)` that does not belong to `S`. -/
def firstOutside : Box := fun i => (b i + S.depth b).toNat

/-- The coordinates of the first box outside of `S`. -/
theorem coe_firstOutside (i : Fin 3) : (S.firstOutside b i : ℤ) = b i + S.depth b :=
  Int.toNat_of_nonneg (neg_le_iff_add_nonneg'.mp (S.neg_le_depth b i))

/-- The first box outside of `S` does not belong to `S`. -/
theorem firstOutside_notMem : S.firstOutside b ∉ S.boxes := by
  rw [S.mem_iff_lt_depth (S.coe_firstOutside b)]
  exact lt_irrefl _

variable {S b}

/-- All boxes on the line of `b` that do not belong to `S` are larger than or equal to the first one. -/
theorem firstOutside_le {c : Box} {k : ℤ} (hc : ∀ i, (c i : ℤ) = b i + k) (h : c ∉ S.boxes) : S.firstOutside b ≤ c :=
  Pi.le_def.mpr fun i => by
    rw [S.mem_iff_lt_depth hc] at h
    have := S.coe_firstOutside b i
    have := hc i
    omega

/-- If `b` does not belong to `S` and one of its coordinates is zero, then it is the first box of its line outside of
`S`. -/
theorem firstOutside_eq_self (hb : b ∉ S.boxes) (h0 : ∃ i, b i = 0) : S.firstOutside b = b := by
  obtain ⟨i, hi⟩ := h0
  have h1 := S.neg_le_depth b i
  rw [← S.depth_pos_iff] at hb
  exact funext fun j => by have := S.coe_firstOutside b j; omega

end BoxSet

/-! ### Finite extensions without boxes of a given weight -/

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ : K} (hε : LinearIndependent ℚ ![ε₁, ε₂]) {S₀ : BoxSet}
  {Z P : Multiset K} (hS : S₀.HasDivisor ε₁ ε₂ Z P) {ψ : K}
  (hrem : ∀ b, S₀.IsRemovable b → sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b = 0)

/-- The states: finite extensions of `S₀` that contain no box `b ∉ S₀` with `σ₃ψ + h_b = 0`. -/
abbrev SkewStates (S₀ : BoxSet) (ε₁ ε₂ ψ : K) : Type :=
  {T : SkewPartition S₀ // ∀ b ∈ T.added, sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b ≠ 0}

/-- The state `T + b`, for an allowed box `b` that can be added. -/
def SkewStates.insertBox (T : SkewStates S₀ ε₁ ε₂ ψ) {b : Box} (hb : T.1.toBoxSet.IsAddable b)
    (h : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b ≠ 0) : SkewStates S₀ ε₁ ε₂ ψ :=
  ⟨T.1.insertBox b hb, (Finset.forall_mem_insert _ _ _).mpr ⟨h, T.2⟩⟩

/-- The state `T - b`, for a box `b` of `T` that can be removed. -/
def SkewStates.eraseBox (T : SkewStates S₀ ε₁ ε₂ ψ) {b : Box} (hb : b ∈ T.1.added) (h : T.1.toBoxSet.IsRemovable b) :
    SkewStates S₀ ε₁ ε₂ ψ :=
  ⟨T.1.eraseBox b h hb, fun c hc => T.2 c (Finset.mem_of_mem_erase hc)⟩

include hε in
/-- **The states at the levels of the corner algebras.** Let `σ₃ψ + h_N = 0`. An extension of `S₀` contains no box
`b ∉ S₀` with `σ₃ψ + h_b = 0` if and only if it does not contain the first box on the line of `N` outside of `S₀`. -/
theorem SkewPartition.forall_added_iff {N : Box} (hψ : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ N = 0)
    {T : SkewPartition S₀} :
    (∀ b ∈ T.added, sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b ≠ 0) ↔ S₀.firstOutside N ∉ T.toBoxSet.boxes := by
  refine ⟨fun h hmem => h _ (hmem.resolve_left (S₀.firstOutside_notMem N)) ?_, fun h b hb e => h ?_⟩
  · rw [(boxWeight_eq_iff hε).mpr ⟨_, S₀.coe_firstOutside N⟩, hψ]
  · obtain ⟨k, hk⟩ := (boxWeight_eq_iff hε).mp (add_left_cancel (e.trans hψ.symm))
    exact T.toBoxSet.isLowerSet (BoxSet.firstOutside_le hk (T.notMem b hb)) (.inr hb)

/-- There are finitely many extensions of `S₀` with `n` boxes. Let `b` be one of the boxes, and let `a ≤ b` be a box
that can be added to `S₀`. All boxes between `a` and `b` belong to the extension, so the coordinates of `b` exceed those
of `a` by less than `n`. -/
instance SkewPartition.finite_size (S₀ : BoxSet) (n : ℕ) : Finite {T : SkewPartition S₀ // T.size = n} := by
  have hA : (⋃ a ∈ {a | S₀.IsAddable a}, Set.Iic (a + fun _ => n)).Finite :=
    S₀.finite_isAddable.biUnion fun a _ => Set.finite_Iic _
  refine Finite.of_injective (β := hA.toFinset.powerset) (fun T => ⟨T.1.added, Finset.mem_powerset.mpr fun b hb => ?_⟩)
    fun T T' h => Subtype.ext (SkewPartition.ext (congrArg Subtype.val h))
  obtain ⟨a, hab, ha⟩ := BoxSet.exists_isAddable_le (T.1.notMem b hb)
  refine hA.mem_toFinset.mpr (Set.mem_biUnion ha fun i => ?_)
  have h1 : Finset.Icc a b ⊆ T.1.added := fun c hc => by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hc
    exact (T.1.isLowerSet h2 (.inr hb)).resolve_left fun h => ha.1 (S₀.isLowerSet h1 h)
  have h2 := (Finset.card_le_card h1).trans_eq T.2
  rw [Pi.card_Icc] at h2
  have h3 := (Finset.single_le_prod (f := fun i => (Finset.Icc (a i) (b i)).card) (fun j _ => by
    rw [Nat.card_Icc]
    have : a j ≤ b j := hab j
    omega) (Finset.mem_univ i)).trans h2
  rw [Nat.card_Icc] at h3
  change b i ≤ a i + n
  omega

/-! ### The basis and the character -/

section Module

variable {M : Type*} [AddCommGroup M] [Module K M] [VertexModule K (W1Inf K ε₁ ε₂ ψ) M]
  (hM : IsIrreducible K (W1Inf K ε₁ ε₂ ψ) M) {ω : ℕ → K} {v : M}
  (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) (hv0 : v ≠ 0) (hω : highestPsi ε₁ ε₂ ψ ω = divisorSeq ε₁ ε₂ ψ Z P)

include hε hS hrem hM hv hv0 hω

/-- **The system of states of the irreducible module that belongs to `S₀`.** Let `M` be an irreducible module of
`W_{1+∞}` of level `ψ` with a highest weight vector `v` on which `ψ(u)` acts by the function of `S₀`. The labels of the
states are the multisets of weights of the finite extensions of `S₀` that contain no box `b ∉ S₀` with `σ₃ψ + h_b = 0`.
The states are a basis of `M`. -/
theorem exists_isStates_skewStates : ∃ (x : Multiset K → M) (a c : Multiset K → K → K), x 0 = v ∧
    (skewModel hε hS ψ (A := fun b => sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b ≠ 0) (fun _ => not_not.mp) hrem).IsStates
      (yangianE ε₁ ε₂ ψ M) (yangianF ε₁ ε₂ ψ M) (yangianPsi ε₁ ε₂ ψ M) x a c ∧
    LinearIndependent K (fun T : SkewStates S₀ ε₁ ε₂ ψ => x (T.1.weights ε₁ ε₂)) ∧
    ⊤ ≤ Submodule.span K (Set.range fun T : SkewStates S₀ ε₁ ε₂ ψ => x (T.1.weights ε₁ ε₂)) := by
  classical
  have _ : CharZero K := algebraRat.charZero K
  have hσ := sigma₃_ne_zero_of_independent hε
  let B := skewModel hε hS ψ (A := fun b => sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b ≠ 0) (fun _ => not_not.mp) hrem
  have hadd := skewModel_add hε hS ψ (A := fun b => sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b ≠ 0) (fun _ => not_not.mp) hrem
  -- the residues at the allowed boxes are not zero, so the theorem on box models applies
  have hres : ∀ Λ ∈ B.mem, ∀ s ∈ B.add Λ, B.res Λ s ≠ 0 := by
    rintro _ ⟨T, hT, rfl⟩ s hs
    obtain ⟨b, h, -, rfl⟩ := (hadd T s).mp hs
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero hσ) (by rwa [add_comm])) (SkewPartition.residue_ne_zero _ _ _ _ _ _)
  obtain ⟨x, a, c, rfl, hx⟩ := B.exists_isStates (yangian_relations ε₁ ε₂ ψ M) hσ hres hv0
    (fun n => by rw [hv.yangianPsi_apply, hω]) hv.yangianF_apply fun n w hw hf => hv.eq_zero_of_yangianF hv0 hM n hw hf
  refine ⟨x, a, c, rfl, hx, SkewModel.linearIndependent hx, ?_⟩
  -- the module is generated by `v`, and the states with `n` boxes span the vectors `e_{j₁} ⋯ e_{jₙ} v`
  rw [← hM.generated_eq_top hv0, hv.generated_eq_iSup_raised]
  refine iSup_le fun n => ?_
  rw [SkewModel.raised_eq_span hx]
  refine Submodule.span_mono ?_
  rintro _ ⟨T, hT, rfl⟩
  exact ⟨⟨T, hT.1⟩, rfl⟩

/-- **The irreducible module that belongs to `S₀`, with the crystal identity.** The basis `x_T` and the numbers
`a(T,b)`, `c(T,b)` of `exists_basis_skewStates` satisfy `a(T,b) c(T+b,b) = -r_T(h_b)` and `c(T,b) a(T-b,b) = r_T(h_b)`,
where `r_T(s) = (s + σ₃ψ)/σ₃ · T.residue s`. Here `σ₃ r_T(s)` is the residue at `u = s` of the eigenvalue of `ψ(u)` on
`x_T`. -/
theorem exists_basis_skewStates_crystal : ∃ (x : Module.Basis (SkewStates S₀ ε₁ ε₂ ψ) K M)
    (a c : SkewStates S₀ ε₁ ε₂ ψ → Box → K), (∀ hT, x ⟨∅, hT⟩ = v) ∧
    (∀ T n, yangianPsi ε₁ ε₂ ψ M n (x T) =
      Yangian.boxPsi ε₁ ε₂ (divisorSeq ε₁ ε₂ ψ Z P) (T.1.weights ε₁ ε₂) n • x T) ∧
    (∀ T j, yangianE ε₁ ε₂ ψ M j (x T) = ∑ᶠ (b : Box) (h : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b ≠ 0)
      (hb : T.1.toBoxSet.IsAddable b), (boxWeight ε₁ ε₂ b ^ j * a T b) • x (T.insertBox hb h)) ∧
    (∀ T j, yangianF ε₁ ε₂ ψ M j (x T) = ∑ᶠ (b : Box) (hb : b ∈ T.1.added) (h : T.1.toBoxSet.IsRemovable b),
      (boxWeight ε₁ ε₂ b ^ j * c T b) • x (T.eraseBox hb h)) ∧
    (∀ T b, sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b ≠ 0 → T.1.toBoxSet.IsAddable b → a T b ≠ 0) ∧
    (∀ T, ∀ b ∈ T.1.added, T.1.toBoxSet.IsRemovable b → c T b ≠ 0) ∧
    (∀ h : K, modeL ε₁ ε₂ ψ M 0 v = h • v → ∀ T, modeL ε₁ ε₂ ψ M 0 (x T) = (h + T.1.size) • x T) ∧
    (∀ T b (h : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b ≠ 0) (hb : T.1.toBoxSet.IsAddable b),
      a T b * c (T.insertBox hb h) b = -((sigma₃ ε₁ ε₂)⁻¹ * (boxWeight ε₁ ε₂ b + sigma₃ ε₁ ε₂ * ψ) *
        T.1.residue ε₁ ε₂ Z P (boxWeight ε₁ ε₂ b))) ∧
    ∀ T b (hb : b ∈ T.1.added) (h : T.1.toBoxSet.IsRemovable b),
      c T b * a (T.eraseBox hb h) b = (sigma₃ ε₁ ε₂)⁻¹ * (boxWeight ε₁ ε₂ b + sigma₃ ε₁ ε₂ * ψ) *
        T.1.residue ε₁ ε₂ Z P (boxWeight ε₁ ε₂ b) := by
  classical
  obtain ⟨x, a, c, rfl, hx, hli, hspan⟩ := exists_isStates_skewStates hε hS hrem hM hv hv0 hω
  refine ⟨.mk hli hspan, fun T b => a (T.1.weights ε₁ ε₂) (boxWeight ε₁ ε₂ b),
    fun T b => c (T.1.weights ε₁ ε₂) (boxWeight ε₁ ε₂ b), fun hT => ?_, fun T n => ?_, fun T j => ?_, fun T j => ?_,
    fun T b h hb => SkewModel.amplitude_ne_zero hx T.2 hb h,
    fun T b hb h => (SkewModel.amplitude_eq_zero_iff hx T.2 hb h).not.mpr (T.2 b hb), fun h hh T => ?_,
    fun T b h hb => SkewModel.amplitude_mul_amplitude hx T.2 hb h,
    fun T b hb h => SkewModel.amplitude_mul_amplitude_eraseBox hx T.2 hb h⟩ <;>
    simp only [Module.Basis.mk_apply]
  · rfl
  · exact hx.psi _ ⟨T.1, T.2, rfl⟩ n
  · exact SkewModel.E_eq_finsum hx T.2 j
  · exact SkewModel.F_eq_finsum hx T.2 j
  · refine modeL_zero_of_mem_raised hh T.1.size _ ?_
    rw [SkewModel.raised_eq_span hx]
    exact Submodule.subset_span ⟨T.1, ⟨T.2, rfl⟩, rfl⟩

/-- **The irreducible module that belongs to `S₀`.** Let `M` be an irreducible module of `W_{1+∞}` of level `ψ` with a
highest weight vector `v` on which `ψ(u)` acts by the function of `S₀`. Then `M` has a basis of vectors `x_T`, labelled
by the finite extensions `T` of `S₀` that contain no box `b ∉ S₀` with `σ₃ψ + h_b = 0`. They are joint eigenvectors of
the `ψ_n`. The `e_j` add a box, and the `f_j` remove a box: `e_j x_T = ∑_b h_bʲ a(T,b) x_{T+b}`,
`f_j x_T = ∑_b h_bʲ c(T,b) x_{T-b}` with numbers `a(T,b) ≠ 0`, `c(T,b) ≠ 0`. `L₀` acts on `x_T` by `h + |T|`, where
`L₀v = hv`. -/
theorem exists_basis_skewStates : ∃ (x : Module.Basis (SkewStates S₀ ε₁ ε₂ ψ) K M)
    (a c : SkewStates S₀ ε₁ ε₂ ψ → Box → K), (∀ hT, x ⟨∅, hT⟩ = v) ∧
    (∀ T n, yangianPsi ε₁ ε₂ ψ M n (x T) =
      Yangian.boxPsi ε₁ ε₂ (divisorSeq ε₁ ε₂ ψ Z P) (T.1.weights ε₁ ε₂) n • x T) ∧
    (∀ T j, yangianE ε₁ ε₂ ψ M j (x T) = ∑ᶠ (b : Box) (h : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b ≠ 0)
      (hb : T.1.toBoxSet.IsAddable b), (boxWeight ε₁ ε₂ b ^ j * a T b) • x (T.insertBox hb h)) ∧
    (∀ T j, yangianF ε₁ ε₂ ψ M j (x T) = ∑ᶠ (b : Box) (hb : b ∈ T.1.added) (h : T.1.toBoxSet.IsRemovable b),
      (boxWeight ε₁ ε₂ b ^ j * c T b) • x (T.eraseBox hb h)) ∧
    (∀ T b, sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b ≠ 0 → T.1.toBoxSet.IsAddable b → a T b ≠ 0) ∧
    (∀ T, ∀ b ∈ T.1.added, T.1.toBoxSet.IsRemovable b → c T b ≠ 0) ∧
    ∀ h : K, modeL ε₁ ε₂ ψ M 0 v = h • v → ∀ T, modeL ε₁ ε₂ ψ M 0 (x T) = (h + T.1.size) • x T :=
  let ⟨x, a, c, h₁, h₂, h₃, h₄, h₅, h₆, h₇, _⟩ := exists_basis_skewStates_crystal hε hS hrem hM hv hv0 hω
  ⟨x, a, c, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩

omit [Algebra ℚ K] [VertexModule K (W1Inf K ε₁ ε₂ ψ) M] hε hS hrem hM hv hv0 hω in
/-- If a basis consists of eigenvectors of `L` with the eigenvalues `μ i`, then the dimension of the eigenspace of `c`
is the number of the `i` with `μ i = c`. -/
theorem finrank_eigenspace_of_basis {ι : Type*} (x : Module.Basis ι K M) {L : Module.End K M} {μ : ι → K}
    (hx : ∀ i, L (x i) = μ i • x i) (c : K) : Module.finrank K (L.eigenspace c) = Nat.card {i // μ i = c} := by
  have h1 : L.eigenspace c = Submodule.span K (Set.range fun i : {i // μ i = c} => x i) := by
    refine le_antisymm (fun v hv => ?_) (Submodule.span_le.mpr ?_)
    · rw [Set.range_comp' x Subtype.val, Subtype.range_coe_subtype, Module.Basis.mem_span_image]
      intro i hi
      -- the coordinate `i` of `Lv` is `μ i` times the one of `v`
      have h2 : x.coord i ∘ₗ L = μ i • x.coord i := x.ext fun j => by
        obtain rfl | hj := eq_or_ne j i
        · simp [hx]
        · simp [hx, hj]
      have h3 := LinearMap.congr_fun h2 v
      rw [LinearMap.comp_apply, Module.End.mem_eigenspace_iff.mp hv, map_smul, LinearMap.smul_apply] at h3
      exact (mul_right_cancel₀ (Finsupp.mem_support_iff.mp hi) h3).symm
    · rintro _ ⟨⟨i, rfl⟩, rfl⟩
      exact Module.End.mem_eigenspace_iff.mpr (hx i)
  rw [h1]
  exact Module.finrank_eq_nat_card_basis (Module.Basis.span (x.linearIndependent.comp _ Subtype.val_injective))

/-- **The character of the irreducible module that belongs to `S₀`.** Let `L₀v = hv`. The dimension of the eigenspace of
`L₀` for `h + n` is the number of the finite extensions of `S₀` with `n` boxes that contain no box `b ∉ S₀` with
`σ₃ψ + h_b = 0`. -/
theorem finrank_eigenspace_skewStates {h : K} (hh : modeL ε₁ ε₂ ψ M 0 v = h • v) (n : ℕ) :
    Module.finrank K ((modeL ε₁ ε₂ ψ M 0).eigenspace (h + n)) =
      Nat.card {T : SkewStates S₀ ε₁ ε₂ ψ // T.1.size = n} := by
  have _ : CharZero K := algebraRat.charZero K
  obtain ⟨x, _, _, -, -, -, -, -, -, hx⟩ := exists_basis_skewStates hε hS hrem hM hv hv0 hω
  rw [finrank_eigenspace_of_basis x (hx h hh)]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun T => by rw [add_right_inj, Nat.cast_inj])

end Module

end W1Infinity
