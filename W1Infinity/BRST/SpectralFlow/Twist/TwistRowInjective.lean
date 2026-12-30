module

public import W1Infinity.BRST.SpectralFlow.Twist.TwistOneColumn

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# The free field realization of the lowest vector of the twist for one column

Let `Ψ` be irrational, `ρ` a representation of `𝔤𝔩(1+M|L)` with a block pair `ρ₁`, `ρ₂` (representations of `𝔤𝔩(1)` and
of `𝔤𝔩(M|L)`), all with finite bases, and `α` a natural number. The map `rowTheta` of `TwistColumns` sends the module
`T(A)` with the twist for one column to the free fields `V_{ρ₁} ⊗ V_{ρ₂} ⊗ P`: it is the twist `rowTwist` of the free
field realization `f = rowLift`, followed by isomorphisms. This file collects what is needed to show that `rowTheta`
does not annihilate the lowest vector `w₀[t₀] = e^{-1}[∏ Ê_{a,r₀}(-d) · t₀]` (the indices `a` odd) for the lowest vector
`t₀` of the block pair; the statement itself is `rowTheta_lowestTwist_ne_zero` in `TwistInjectiveRow`.

* `pair_x_eq_zero_of_number`: **a vector without letters `x` and of the number zero has no letters `y`.** The mode
  `y_b(n)`, `n ≥ 0`, removes a letter `x_b(-n-1)`, and `x_u(n)` removes a letter `y_u(-n-1)`.
* `exists_twistTop_of_isBlockPair`: the lowest vector `t₀` of a block pair is a top vector, a highest vector of
  `𝔤𝔩(M|L)` for an order, and an eigenvector of `E_{r₀r₀}` for the weight `w` of all basis vectors of `ρ₁`.
* `prod_rowPairField_y_rowLift_letter`, `prod_rowNumber_rowLift_letter`, `prod_rowPairField_x_rowLift_letter`: the
  image `f(t₀)` of the letter of `t₀` has no letters `x`, has the number zero, and has no letters `y`.
* `prod_rowPairField_x_rowLift_lowestClosed`: the modes `x_c(m)`, `c` even, `m ≥ 0`, annihilate the image of
  `∏ Ê_{a,r₀}(-d) · t₀`.
* `towerDiv_rowData_ne_zero`: **`e^{-1} u ≠ 0` in the twist of the free fields** if the modes `x_c(m)`, `c` even,
  `0 ≤ m < α`, annihilate `u ≠ 0`.
* `rowTwist_eq_zero_of_rowTheta`: `rowTheta` vanishes only where `rowTwist` vanishes.

*Proofs.* The free field realization maps `E_{a,r₀}` to `y_a` and `E_{r₀r₀}` to `h - N`, where `h` is the current of
`𝔤𝔩(1)` and `N = ∑_b y_b x_b` (`rowExtHom_rootCurr`, `rowExtHom_diag`). The nonnegative modes of `E_{a,r₀}` annihilate
the letter of a top vector, so the nonnegative modes of `y_a` annihilate `f(t₀)`. The zero mode of `E_{r₀r₀}` acts on
the letter of `t₀` by `w`, and `h` acts by `w` on the Weyl module of `ρ₁` (`sum_prod_neg_weyl`), so `N f(t₀) = 0`.
Since `[N₍₀₎, x_u(n)] = -x_u(n)` and the modes `x_u(n)`, `n ≥ 0`, commute with the modes `y_b(k)`, `k ≥ 0`, up to
signs, the vectors without letters `x` on which `N` has a negative eigenvalue form a space stable under these modes. A
nonzero vector of it annihilated by all `x_u(n)` would have `N = 0` by `normal_of_killed`; by
`exists_killed_pairs` the space is zero, and it contains `x_u(n) f(t₀)`. The even `x_c(m)` commute with the odd fields
`y_a` (`comm_one`). In the twist of the free fields the operators of the data are `1 ⊗ 1 ⊗ y_c(-m-1)`
(`towerE_rowData`), and the modes `1 ⊗ 1 ⊗ x_c(m)` are dual to them and locally nilpotent, so
`ModeLocalization.towerDiv_one_ne_zero` applies. The maps after `rowTwist` in `rowTheta` are isomorphisms and tensor
products of injective maps.
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST.Hook

open VertexAlgebraTools VertexSuperAlgebra LinearOPE
open Module.End (eigenspace mem_eigenspace_iff)
open scoped TensorProduct

/-! ### Vectors without letters `x` and of the number zero -/

section Descent

variable {K : Type*} [Field K] [Algebra ℚ K] {J : Type*} [DecidableEq J] [Fintype J] {q : J → Parity} {W : Type*}
  [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W] {ψ : J ⊕ J → W} (h : HasOPE (pairOPE K q) ψ)
include h

/-- **A vector without letters `x` and of the number zero has no letters `y`.** Let `ψ` be free pairs in a vertex
superalgebra whose pair energy is diagonalizable with natural eigenvalues. If the nonnegative modes of all `y_b`
annihilate `f`, and the zero mode of the number `N = ∑_b y_b x_b` annihilates `f`, then the nonnegative modes of all
`x_u` annihilate `f`. -/
theorem pair_x_eq_zero_of_number (htop : ⨆ n : ℕ, eigenspace (pairEnergy K q ψ) (n : K) = ⊤) {f : W}
    (hy : ∀ b (n : ℕ), prod (𝕜 := K) (n : ℤ) (ψ (.inr b)) f = 0)
    (hN : prod (𝕜 := K) 0 (∑ b, bilinear K ψ (b, b)) f = 0) (u : J) (n : ℕ) :
    prod (𝕜 := K) (n : ℤ) (ψ (.inl u)) f = 0 := by
  have : CharZero K := algebraRat.charZero K
  set Nv := ∑ b, bilinear K ψ (b, b) with hNv
  have hNe : proj (𝕜 := K) Parity.even Nv = Nv := by
    rw [hNv, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have := bilinear_homog h (b, b)
    rwa [show q (b, b).1 + q (b, b).2 = Parity.even from Parity.add_self _] at this
  -- every mode of `x_u` lowers the eigenvalue of the zero mode of `N` by one
  have hNx : ∀ u, prod (𝕜 := K) 0 Nv (ψ (.inl u)) = -ψ (.inl u) := fun u => by
    rw [hNv, map_sum, LinearMap.sum_apply]
    have e : ∀ b, prod (𝕜 := K) ((0 : ℕ) : ℤ) (bilinear K ψ (b, b)) (ψ (.inl u)) =
        if b = u then -ψ (.inl u) else 0 := fun b => by
      rw [bilinear_x h]
      by_cases hb : b = u
      · subst hb
        simp [Parity.add_self]
      · simp [hb]
    simp only [Nat.cast_zero] at e
    rw [Finset.sum_congr rfl fun b _ => e b, Finset.sum_ite_eq' Finset.univ u, ite_eq_left (Finset.mem_univ u)]
  have hcomm : ∀ u (m : ℤ) v, prod (𝕜 := K) 0 Nv (prod (𝕜 := K) m (ψ (.inl u)) v) =
      prod (𝕜 := K) m (ψ (.inl u)) (prod (𝕜 := K) 0 Nv v) - prod (𝕜 := K) m (ψ (.inl u)) v := fun u m v => by
    rw [VertexAlgebraTools.even_deriv hNe, hNx, map_neg, LinearMap.neg_apply]
    abel
  -- the modes `y_b₍ₖ₎` and `x_u₍ₙ₎` with `k, n ≥ 0` supercommute
  have hyx : ∀ b u (k m : ℕ) v, prod (𝕜 := K) (k : ℤ) (ψ (.inr b)) (prod (𝕜 := K) (m : ℤ) (ψ (.inl u)) v) =
      Parity.koszulSign K (q b) (q u) • prod (𝕜 := K) (m : ℤ) (ψ (.inl u)) (prod (𝕜 := K) (k : ℤ) (ψ (.inr b)) v) :=
    fun b u k m v => by
      have e := VertexAlgebraTools.comm_one (h.homog (.inr b)) (h.homog (.inl u)) (fun j hj => by
        rw [pair_yx h, ite_eq_right (by omega)]) (k : ℤ) (m : ℤ) v
      have e0 := pair_yx h b u 0
      rw [Nat.cast_zero] at e0
      rw [e0] at e
      rw [e]
      split_ifs
      · rw [map_smul, LinearMap.smul_apply, vac_prod_ne _ _ (by omega), smul_zero, add_zero]
        rfl
      · rw [map_zero, LinearMap.zero_apply, add_zero]
        rfl
  -- the vectors without letters `x`, and the eigenvectors of `N` with negative eigenvalues
  let X : Submodule K W := ⨅ (b : J) (k : ℕ), LinearMap.ker (prod (𝕜 := K) (k : ℤ) (ψ (.inr b)))
  have hX : ∀ v, v ∈ X ↔ ∀ b (k : ℕ), prod (𝕜 := K) (k : ℤ) (ψ (.inr b)) v = 0 := fun v => by
    simp only [X, Submodule.mem_iInf, LinearMap.mem_ker]
  let E : Submodule K W := ⨆ k : ℕ, eigenspace (prod (𝕜 := K) 0 Nv) (-((k : K) + 1))
  -- the modes `x_u₍ₙ₎`, `n ≥ 0`, preserve both
  have hstab : ∀ a ∈ {a : (J ⊕ J) × ℕ | ∃ u, a.1 = .inl u}, ∀ t ∈ E ⊓ X, prod (𝕜 := K) (a.2 : ℤ) (ψ a.1) t ∈ E ⊓ X := by
    rintro ⟨_, m⟩ ⟨u, rfl⟩ t ht
    obtain ⟨htE, htX⟩ := Submodule.mem_inf.mp ht
    refine Submodule.mem_inf.mpr ⟨?_, (hX _).mpr fun b k => ?_⟩
    · refine Submodule.iSup_induction (fun k : ℕ => eigenspace (prod (𝕜 := K) 0 Nv) (-((k : K) + 1)))
        (motive := fun v => prod (𝕜 := K) (m : ℤ) (ψ (.inl u)) v ∈ E) htE (fun k v hv => ?_) ?_ (fun v w hv hw => ?_)
      · refine Submodule.mem_iSup_of_mem (k + 1) (mem_eigenspace_iff.mpr ?_)
        rw [hcomm, mem_eigenspace_iff.mp hv, map_smul]
        push_cast
        module
      · rw [map_zero]
        exact zero_mem _
      · rw [map_add]
        exact add_mem hv hw
    · rw [hyx, (hX t).mp htX b k, map_zero, smul_zero]
  -- a nonzero vector of `E ⊓ X` killed by all `x_u₍ₙ₎` would be killed by `N`
  have hQ : E ⊓ X = ⊥ := by
    by_contra h0
    obtain ⟨t, htQ, ht0, hkill⟩ := exists_killed_pairs h htop _ hstab h0
    obtain ⟨htE, htX⟩ := Submodule.mem_inf.mp htQ
    have hN0 : prod (𝕜 := K) 0 Nv t = 0 := by
      rw [hNv, map_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun b _ => ?_
      have := VertexAlgebraTools.normal_of_killed (h.homog (.inr b)) (h.homog (.inl b)) ((hX t).mp htX b)
        (fun j => hkill ⟨.inl b, j⟩ ⟨b, rfl⟩) 0
      exact this
    have h1 : t ∈ eigenspace (prod (𝕜 := K) 0 Nv) 0 := mem_eigenspace_iff.mpr (by rw [hN0, zero_smul])
    have hle : E ≤ ⨆ (μ : K) (_ : μ ≠ 0), eigenspace (prod (𝕜 := K) 0 Nv) μ :=
      iSup_le fun (k : ℕ) => le_iSup₂_of_le (f := fun (μ : K) (_ : μ ≠ 0) => eigenspace (prod (𝕜 := K) 0 Nv) μ)
        (-((k : K) + 1)) (neg_ne_zero.mpr (Nat.cast_add_one_ne_zero k)) le_rfl
    have h2 := hle htE
    exact ht0 ((Submodule.disjoint_def.mp (Module.End.eigenspaces_iSupIndep _ 0)) t h1 h2)
  -- the vector `x_u₍ₙ₎ f` lies in `E ⊓ X`
  have hmem : prod (𝕜 := K) (n : ℤ) (ψ (.inl u)) f ∈ E ⊓ X := by
    refine Submodule.mem_inf.mpr ⟨Submodule.mem_iSup_of_mem 0 (mem_eigenspace_iff.mpr ?_),
      (hX _).mpr fun b k => ?_⟩
    · rw [hcomm, hN, map_zero, zero_sub, Nat.cast_zero, zero_add, neg_one_smul]
    · rw [hyx, hy, map_zero, smul_zero]
  rw [hQ] at hmem
  exact (Submodule.mem_bot K).mp hmem

end Descent

/-! ### Linear maps on tensor products -/

section TensorMaps

variable {K : Type*} [Field K]

/-- **Local nilpotence passes to `1 ⊗ A`**: if every vector is annihilated by a power of `A`, then every vector of
`M ⊗ N` is annihilated by a power of `1 ⊗ A`. -/
theorem exists_pow_lTensor_eq_zero {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {A : Module.End K N} (hA : ∀ y, ∃ n : ℕ, (A ^ n) y = 0) (z : M ⊗[K] N) :
    ∃ n : ℕ, (LinearMap.lTensor M A ^ n) z = 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    obtain ⟨n, hn⟩ := hA y
    exact ⟨n, by rw [LinearMap.lTensor_pow, LinearMap.lTensor_tmul, hn, TensorProduct.tmul_zero]⟩
  | add z z' hz hz' =>
    obtain ⟨n, hn⟩ := hz
    obtain ⟨n', hn'⟩ := hz'
    refine ⟨n + n', ?_⟩
    have e1 : (LinearMap.lTensor M A ^ (n + n')) z = 0 := by
      rw [add_comm, pow_add, mul_apply_eq_comp, hn, map_zero]
    have e2 : (LinearMap.lTensor M A ^ (n + n')) z' = 0 := by
      rw [pow_add, mul_apply_eq_comp, hn', map_zero]
    rw [map_add, e1, e2, add_zero]

/-- Two linear maps on `M ⊗ (N ⊗ P)` that agree on the vectors `x ⊗ (y ⊗ z)` are equal. -/
theorem tensor_tensor_ext {M N P Q : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    [AddCommGroup P] [Module K P] [AddCommGroup Q] [Module K Q] {f g : M ⊗[K] (N ⊗[K] P) →ₗ[K] Q}
    (h : ∀ x y z, f (x ⊗ₜ (y ⊗ₜ z)) = g (x ⊗ₜ (y ⊗ₜ z))) : f = g :=
  TensorProduct.ext' fun x w => by
    induction w using TensorProduct.inductionOn with
    | tmul y z => exact h x y z
    | add w w' hw hw' => rw [TensorProduct.tmul_add, map_add, map_add, hw, hw']

/-- A commutation relation `[A, B] = c` passes to `1 ⊗ 1 ⊗ A` and `1 ⊗ 1 ⊗ B`. -/
theorem lTensor_lTensor_mul_eq {M N P : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    [AddCommGroup P] [Module K P] {A B : Module.End K P} {c : K} (h : A * B = B * A + c • 1) :
    LinearMap.lTensor M (LinearMap.lTensor N A) * LinearMap.lTensor M (LinearMap.lTensor N B) =
      LinearMap.lTensor M (LinearMap.lTensor N B) * LinearMap.lTensor M (LinearMap.lTensor N A) + c • 1 := by
  refine tensor_tensor_ext fun x y z => ?_
  have hz := LinearMap.congr_fun h z
  simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self] at hz
  simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
    LinearMap.lTensor_tmul, hz, TensorProduct.tmul_add, TensorProduct.tmul_smul]

/-- The maps `f ⊗ g ⊗ 1` commute with the operators `1 ⊗ 1 ⊗ A`. -/
theorem map_map_lTensor_lTensor {M M' N N' P : Type*} [AddCommGroup M] [Module K M] [AddCommGroup M'] [Module K M']
    [AddCommGroup N] [Module K N] [AddCommGroup N'] [Module K N'] [AddCommGroup P] [Module K P] (f : M →ₗ[K] M')
    (g : N →ₗ[K] N') (A : Module.End K P) (v : M ⊗[K] (N ⊗[K] P)) :
    TensorProduct.map f (TensorProduct.map g LinearMap.id) (LinearMap.lTensor M (LinearMap.lTensor N A) v) =
      LinearMap.lTensor M' (LinearMap.lTensor N' A) (TensorProduct.map f (TensorProduct.map g LinearMap.id) v) :=
  LinearMap.congr_fun (tensor_tensor_ext
    (f := TensorProduct.map f (TensorProduct.map g LinearMap.id) ∘ₗ LinearMap.lTensor M (LinearMap.lTensor N A))
    (g := LinearMap.lTensor M' (LinearMap.lTensor N' A) ∘ₗ TensorProduct.map f (TensorProduct.map g LinearMap.id))
    fun _ _ _ => rfl) v

end TensorMaps

variable {K : Type u} [Field K] [Algebra ℚ K] {I I₀ J J₁ J₂ : Type} [Fintype I] [DecidableEq I] [Fintype I₀]
  [DecidableEq I₀] {p : I → Parity} {p₀ : I₀ → Parity}

/-! ### The lowest vector of a block pair -/

section BlockTop

variable {ρ : GlRep K (rowParity (n := 1) p) J} {ρ₁ : GlRep K (rowParity (n := 1) p₀) J₁} {ρ₂ : GlRep K p J₂}
  [IsEmpty I₀]

omit [Fintype I] [Fintype I₀] in
/-- **The lowest vector of a block pair is a top vector of the weight of `ρ₁`**: it is annihilated by all `E_{a,r₀}`
and by all `E_ab` with `a` before `b` for an order of `I`, it has the weight `w` of the lowest vector of `ρ₁` at `r₀`,
and all basis vectors of `ρ₁` have this weight. -/
theorem exists_twistTop_of_isBlockPair (hb : ρ.IsBlockPair (rowSplit I I₀) ρ₁ ρ₂) :
    ∃ (o : List I) (t₀ : J →₀ K) (w : ℤ), IsOrder o ∧ IsTwistTop ρ t₀ ∧ t₀ ≠ 0 ∧
      (o.Pairwise fun a b => ρ.op (.inr a, .inr b) t₀ = 0) ∧
        ρ.op (.inl 0, .inl 0) t₀ = (w : K) • t₀ ∧ ∀ j, ρ₁.wt j (.inl 0) = w := by
  classical
  have : CharZero K := algebraRat.charZero K
  obtain ⟨o₁, o₂, w₁, w₂, v, v₁, v₂, ho₁, ho₂, hv, hv₁, hv₂⟩ := hb.exists_lowest
  obtain ⟨h1, h2, h3⟩ := (pairwise_joinOrder _).mp hv.lower
  have hr : ∀ r : Row 1 I₀, r = .inl 0 := fun r => by
    rcases r with i | a
    · exact congrArg Sum.inl (Subsingleton.elim _ _)
    · exact isEmptyElim a
  have hs : (rowSplit I I₀).symm (.inl (.inl 0)) = .inl 0 := rfl
  refine ⟨o₂.reverse, v, w₁ (.inl 0), ⟨List.nodup_reverse.mpr ho₂.nodup, fun i => List.mem_reverse.mpr (ho₂.mem i)⟩,
    ⟨fun a c => ?_, fun c d hcd => absurd hcd (by omega)⟩, hv.ne_zero, List.pairwise_reverse.mpr h2, ?_, fun j => ?_⟩
  · rw [Fin.fin_one_eq_zero c]
    have := h3 _ (ho₁.mem (.inl 0)) a (ho₂.mem a)
    rwa [hs] at this
  · have := hv.weight (.inl 0)
    exact this
  · -- all basis vectors of the irreducible representation `ρ₁` of `𝔤𝔩(1)` have the weight of `v₁`
    let S : Submodule K (J₁ →₀ K) := Finsupp.supported K K {j | ρ₁.wt j (.inl 0) = w₁ (.inl 0)}
    have hS : ∀ (x : Row 1 I₀ × Row 1 I₀) (u : J₁ →₀ K), u ∈ S → ρ₁.op x u ∈ S := fun x u hu => by
      obtain ⟨r, s⟩ := x
      rw [hr r, hr s]
      refine (Finsupp.mem_supported K _).mpr fun i hi => ?_
      have h4 : (ρ₁.op (.inl 0, .inl 0) u) i ≠ 0 := Finsupp.mem_support_iff.mp hi
      rw [GlRep.op_diag_apply] at h4
      exact (Finsupp.mem_supported K _).mp hu (Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul h4))
    have hv₁S : v₁ ∈ S := (Finsupp.mem_supported K _).mpr fun i hi => by
      have := GlRep.hasWeight_iff.mp hv₁.weight i (Finsupp.mem_support_iff.mp hi)
      change ρ₁.wt i (.inl 0) = w₁ (.inl 0)
      rw [this]
    rcases hb.irreducible₁.2 S hS with h4 | h4
    · exact absurd ((Submodule.mem_bot K).mp (h4 ▸ hv₁S)) hv₁.ne_zero
    · have h5 : Finsupp.single j (1 : K) ∈ S := h4 ▸ Submodule.mem_top
      exact (Finsupp.mem_supported K _).mp h5 (by simp)

end BlockTop

/-! ### The pairs in the free fields -/

section RowPairs

variable (Ψ : K) (ρ₁ : GlRep K (rowParity (n := 1) p₀) J₁) (ρ₂ : GlRep K p J₂)

/-- The fields `x_a`, `y_a` of the pairs in the algebra of the free fields with letters. -/
def rowPairField (a : I ⊕ I) : RowExt Ψ ρ₁ ρ₂ := vac (𝕜 := K) ⊗ₜ (vac (𝕜 := K) ⊗ₜ Voa.gen (pairOPE K p) a)

/-- The fields `x_a`, `y_a` in the algebra of the free fields with letters have the operator products of the free
pairs. -/
theorem rowPairField_hasOPE : HasOPE (pairOPE K p) (rowPairField Ψ ρ₁ ρ₂) :=
  ((gen_hasOPE (pairOPE K p)).map (VertexAlgebraTools.tensorInrHom (𝕜 := K)
    (V := ρ₂.Ext (Ψ - sdim K p) 1))).map (VertexAlgebraTools.tensorInrHom (𝕜 := K) (V := NegExt (0 : Fin 1) Ψ ρ₁))

/-- The images of the fields of the pairs of the matter algebra. -/
theorem rowIncl_matterPair (a : I ⊕ I) :
    rowIncl Ψ ρ₁ ρ₂ (vac (𝕜 := K) ⊗ₜ matterPair p Ψ a) = rowPairField Ψ ρ₁ ρ₂ a := by
  change negIncl (0 : Fin 1) Ψ ρ₁ (vac (𝕜 := K)) ⊗ₜ[K] matterIncl Ψ ρ₂ (matterPair p Ψ a) = _
  rw [VertexAlgHom.map_vac, matterIncl_pair]
  rfl

/-- The energy of the pairs is diagonalizable with natural eigenvalues. -/
theorem iSup_eigenspace_pairEnergy_rowPairField :
    ⨆ n : ℕ, eigenspace (pairEnergy K p (rowPairField Ψ ρ₁ ρ₂)) (n : K) = ⊤ := by
  have : CharZero K := algebraRat.charZero K
  have h₂ : HasOPE (pairOPE K p) fun a => vac (𝕜 := K) (V := ρ₂.Ext (Ψ - sdim K p) 1) ⊗ₜ[K] Voa.gen (pairOPE K p) a :=
    (gen_hasOPE (pairOPE K p)).map (VertexAlgebraTools.tensorInrHom (𝕜 := K))
  have hE : pairEnergy K p (rowPairField Ψ ρ₁ ρ₂) = tensorSum (0 : Module.End K (NegExt (0 : Fin 1) Ψ ρ₁))
      (tensorSum (0 : Module.End K (ρ₂.Ext (Ψ - sdim K p) 1)) (pairWeight p).energy) := by
    change pairEnergy K p (fun a => vac (𝕜 := K) ⊗ₜ[K] (vac (𝕜 := K) ⊗ₜ[K] Voa.gen (pairOPE K p) a)) = _
    rw [pairEnergy_inr h₂, pairEnergy_inr (gen_hasOPE (pairOPE K p)), pairEnergy_gen]
  rw [hE]
  exact iSup_eigenspace_tensorSum iSup_eigenspace_zero (iSup_eigenspace_tensorSum iSup_eigenspace_zero
    (pairWeight p).iSup_wtSpace)

variable [IsEmpty I₀]

/-- The roots `E_{a,r₀}` are mapped to the fields `y_a`. -/
theorem rowExtHom_rootCurr (a : I) :
    rowExtHom Ψ ρ₁ ρ₂ (rootCurr p (0 : Fin 1) Ψ a) = rowPairField Ψ ρ₁ ρ₂ (.inr a) := by
  rw [rootCurr, rowExtHom_neg, ← rowIncl_matterPair]
  rfl

/-- **The current `E_{r₀r₀}`** is mapped to `h - N`, where `N = ∑_b y_b x_b` counts the letters `y` minus the letters
`x`. -/
theorem rowExtHom_diag : rowExtHom Ψ ρ₁ ρ₂ (neg p (0 : Fin 1) Ψ (.inl 0) (.inl 0)) =
    negIncl (0 : Fin 1) Ψ ρ₁ (neg p₀ (0 : Fin 1) Ψ (.inl 0) (.inl 0)) ⊗ₜ vac (𝕜 := K) -
      ∑ b, bilinear K (rowPairField Ψ ρ₁ ρ₂) (b, b) := by
  rw [rowExtHom_neg]
  change rowIncl Ψ ρ₁ ρ₂ (_ - ∑ b, _) = _
  rw [map_sub, map_sum]
  congr 1
  · change negIncl (0 : Fin 1) Ψ ρ₁ _ ⊗ₜ[K] matterIncl Ψ ρ₂ (vac (𝕜 := K)) = _
    rw [VertexAlgHom.map_vac]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [VertexAlgHom.map_prod, rowIncl_matterPair, rowIncl_matterPair]
    rfl

end RowPairs

/-! ### The image of the letters of a top vector -/

section Lift

variable {Ψ : K} {ρ : GlRep K (rowParity (n := 1) p) J} {ρ₁ : GlRep K (rowParity (n := 1) p₀) J₁}
  {ρ₂ : GlRep K p J₂} [IsEmpty I₀] [Finite J] [Finite J₁] [Finite J₂] (hb : ρ.IsBlockPair (rowSplit I I₀) ρ₁ ρ₂)

omit [Finite J] in
/-- The free field realization intertwines the mode `n` of a current `Ê_x` of the affine algebra of `𝔤𝔩(1+M|L)`,
acting on the Weyl module, with the mode `n` of the image of the current. -/
theorem rowLift_op (x : Neg I (0 : Fin 1)) (n : ℤ) (v : NegExt (0 : Fin 1) Ψ ρ) :
    rowLift Ψ hb (Voa.op ((negOPE p (0 : Fin 1) Ψ).extend (negRep (0 : Fin 1) Ψ ρ)) (.inl x) n v) =
      prod (𝕜 := K) n (rowExtHom Ψ ρ₁ ρ₂ (neg p (0 : Fin 1) Ψ x.1.1 x.1.2)) (rowLift Ψ hb v) := by
  rw [← Voa.prod_gen, gen_inl, rowLift_act]

omit [Finite J] in
/-- **The image of the letter of a top vector has no letters `x`**: the nonnegative modes of all `y_b` annihilate
it. -/
theorem prod_rowPairField_y_rowLift_letter {t : J →₀ K} (ht : IsTwistTop ρ t) (b : I) (n : ℕ) :
    prod (𝕜 := K) (n : ℤ) (rowPairField Ψ ρ₁ ρ₂ (.inr b)) (rowLift Ψ hb (letterMap (negRep (0 : Fin 1) Ψ ρ) t)) =
      0 := by
  have e : negIncl (0 : Fin 1) Ψ ρ (neg p (0 : Fin 1) Ψ (.inr b) (.inl 0)) =
      Voa.gen ((negOPE p (0 : Fin 1) Ψ).extend (negRep (0 : Fin 1) Ψ ρ)) (.inl (rootNeg (0 : Fin 1) b)) :=
    (gen_inl (0 : Fin 1) Ψ ρ (rootNeg (0 : Fin 1) b)).symm
  rw [← rowExtHom_rootCurr, rootCurr, ← rowLift_act, e, Voa.prod_gen]
  rcases n with _ | n
  · rw [Nat.cast_zero, op_letterMap_zero]
    change rowLift Ψ hb (letterMap (negRep (0 : Fin 1) Ψ ρ) (ρ.op (.inr b, .inl 0) t)) = 0
    rw [ht.1 b 0, map_zero, map_zero]
  · rw [op_letterMap_pos _ _ (by omega), map_zero]

omit [Finite J] in
/-- **The image of the letter of a vector of the weight of `ρ₁` has the number zero**: if `E_{r₀r₀}` acts on `t` by
the weight `w` of all basis vectors of `ρ₁`, then the zero mode of `N = ∑_b y_b x_b` annihilates the image of the
letter of `t`, because `E_{r₀r₀} ↦ h - N` and `h` acts by `w` on the Weyl module of `ρ₁`. -/
theorem prod_rowNumber_rowLift_letter {t : J →₀ K} {w : ℤ} (ht : ρ.op (.inl 0, .inl 0) t = (w : K) • t)
    (hw : ∀ j, ρ₁.wt j (.inl 0) = w) :
    prod (𝕜 := K) 0 (∑ b, bilinear K (rowPairField Ψ ρ₁ ρ₂) (b, b))
      (rowLift Ψ hb (letterMap (negRep (0 : Fin 1) Ψ ρ) t)) = 0 := by
  obtain ⟨f, hf⟩ : ∃ f, f = rowLift Ψ hb (letterMap (negRep (0 : Fin 1) Ψ ρ) t) := ⟨_, rfl⟩
  rw [← hf]
  -- the zero mode of `E_{r₀r₀}` acts by `w`
  have h1 : prod (𝕜 := K) 0 (rowExtHom Ψ ρ₁ ρ₂ (neg p (0 : Fin 1) Ψ (.inl 0) (.inl 0))) f = (w : K) • f := by
    have e : negIncl (0 : Fin 1) Ψ ρ (neg p (0 : Fin 1) Ψ (.inl 0) (.inl 0)) =
        Voa.gen ((negOPE p (0 : Fin 1) Ψ).extend (negRep (0 : Fin 1) Ψ ρ)) (.inl ⟨(.inl 0, .inl 0), (sub_self _).le⟩) :=
      (gen_inl (0 : Fin 1) Ψ ρ ⟨(.inl 0, .inl 0), (sub_self _).le⟩).symm
    rw [hf, ← rowLift_act, e, Voa.prod_gen, op_letterMap_zero]
    change rowLift Ψ hb (letterMap (negRep (0 : Fin 1) Ψ ρ) (ρ.op (.inl 0, .inl 0) t)) = _
    rw [ht, map_smul, map_smul]
  -- the current `h` of `𝔤𝔩(1)` acts by `w` on the Weyl module of `ρ₁`
  have h2 : prod (𝕜 := K) 0 (negIncl (0 : Fin 1) Ψ ρ₁ (neg p₀ (0 : Fin 1) Ψ (.inl 0) (.inl 0)) ⊗ₜ vac (𝕜 := K)) f =
      (w : K) • f := by
    have hmem : f ∈ rowModule Ψ ρ₁ ρ₂ := hf ▸ rowLift_mem Ψ hb (letterMap_mem_weyl _ t)
    refine mem_eigenspace_iff.mp ((Submodule.span_le (p := eigenspace (prod (𝕜 := K) 0
      (negIncl (0 : Fin 1) Ψ ρ₁ (neg p₀ (0 : Fin 1) Ψ (.inl 0) (.inl 0)) ⊗ₜ vac (𝕜 := K))) (w : K))).mpr ?_ hmem)
    rintro _ ⟨v, hv, v', -, rfl⟩
    refine mem_eigenspace_iff.mpr ?_
    rw [VertexAlgebraTools.tensor_prod_vac_right_tmul, TensorProduct.smul_tmul']
    congr 1
    have := sum_prod_neg_weyl (ρ := ρ₁) (e := w) (fun j => by simp [Fintype.sum_sum_type, hw j]) hv
    simpa [Fintype.sum_sum_type] using this
  rw [rowExtHom_diag, map_sub, LinearMap.sub_apply, h2, sub_eq_self] at h1
  exact h1

omit [Finite J] in
/-- **The image of the letter of a top vector of the weight of `ρ₁` has no letters `y`**: the nonnegative modes of all
`x_u` annihilate it (`pair_x_eq_zero_of_number`). -/
theorem prod_rowPairField_x_rowLift_letter {t : J →₀ K} (ht : IsTwistTop ρ t) {w : ℤ}
    (htw : ρ.op (.inl 0, .inl 0) t = (w : K) • t) (hw : ∀ j, ρ₁.wt j (.inl 0) = w) (u : I) (n : ℕ) :
    prod (𝕜 := K) (n : ℤ) (rowPairField Ψ ρ₁ ρ₂ (.inl u)) (rowLift Ψ hb (letterMap (negRep (0 : Fin 1) Ψ ρ) t)) = 0 :=
  pair_x_eq_zero_of_number (rowPairField_hasOPE Ψ ρ₁ ρ₂) (iSup_eigenspace_pairEnergy_rowPairField Ψ ρ₁ ρ₂)
    (prod_rowPairField_y_rowLift_letter hb ht) (prod_rowNumber_rowLift_letter hb htw hw) u n

omit [Finite J] in
/-- **The image of the lowest closed vector has no letters `y` of the even pairs**: for even `c` and `m ≥ 0` the mode
`x_c(m)` annihilates the image of `∏ Ê_{a,r₀}(-d) · t` (the indices `a` odd), because it commutes with the odd fields
`y_a`, the images of the odd roots. -/
theorem prod_rowPairField_x_rowLift_lowestClosed {t : J →₀ K} (ht : IsTwistTop ρ t) {w : ℤ}
    (htw : ρ.op (.inl 0, .inl 0) t = (w : K) • t) (hw : ∀ j, ρ₁.wt j (.inl 0) = w) (α : ℕ) {c : I}
    (hc : p c = Parity.even) (m : ℕ) :
    prod (𝕜 := K) (m : ℤ) (rowPairField Ψ ρ₁ ρ₂ (.inl c)) (rowLift Ψ hb (lowestClosed (q := (0 : Fin 1)) rfl Ψ ρ α t)) =
      0 := by
  have h := rowPairField_hasOPE Ψ ρ₁ ρ₂
  have key : ∀ L : List (Neg I (0 : Fin 1) × ℤ), (∀ y ∈ L, ∃ a, p a = Parity.odd ∧ y.1 = rootNeg (0 : Fin 1) a) →
      prod (𝕜 := K) (m : ℤ) (rowPairField Ψ ρ₁ ρ₂ (.inl c))
        (rowLift Ψ hb (negWordOp (0 : Fin 1) Ψ ρ L (letterMap (negRep (0 : Fin 1) Ψ ρ) t))) = 0 := by
    intro L
    induction L with
    | nil =>
      intro _
      rw [negWordOp_nil]
      exact prod_rowPairField_x_rowLift_letter hb ht htw hw c m
    | cons y L ih =>
      intro hL
      obtain ⟨a, ha, hy⟩ := hL y List.mem_cons_self
      have hca : c ≠ a := fun e => by rw [e, ha] at hc; cases hc
      rw [negWordOp_cons, rowLift_op, hy]
      change prod (𝕜 := K) _ _ (prod (𝕜 := K) y.2 (rowExtHom Ψ ρ₁ ρ₂ (rootCurr p (0 : Fin 1) Ψ a)) _) = 0
      rw [rowExtHom_rootCurr]
      have e := VertexAlgebraTools.comm_one (h.homog (.inl c)) (h.homog (.inr a)) (fun j hj => by
        rw [pair_xy h, ite_eq_right (by omega)]) (m : ℤ) y.2
          (rowLift Ψ hb (negWordOp (0 : Fin 1) Ψ ρ L (letterMap (negRep (0 : Fin 1) Ψ ρ) t)))
      have e0 := pair_xy h c a 0
      rw [Nat.cast_zero, ite_eq_right fun h => hca h.2] at e0
      rw [e, ih fun z hz => hL z (List.mem_cons_of_mem _ hz), map_zero, smul_zero, zero_add, e0, map_zero,
        LinearMap.zero_apply]
  exact key _ fun y hy => by
    obtain ⟨a, ha, h1, -⟩ := (mem_oddRootWord rfl).mp hy
    exact ⟨a, ha, h1⟩

end Lift

/-! ### The twist of the free fields -/

section Tower

variable {Ψ : K} {α : ℕ} {ρ₁ : GlRep K (rowParity (n := 1) p₀) J₁} {ρ₂ : GlRep K p J₂}

/-- The modes of `1 ⊗ 1 ⊗ b` for an even `b` act on the third factor of the three factors of the free fields. -/
theorem rowBundled_act_vac_vac_tmul {b : FreePairs K p} (hb : proj (𝕜 := K) Parity.even b = b) (n : ℤ)
    (x : (flowBundled (0 : Fin 1) ![α] Ψ ρ₁).carrier) (y : ρ₂.weylModule Ψ) (z : FreePairs K p) :
    (rowBundled Ψ ρ₂ α ρ₁).mod.act n (vac (𝕜 := K) ⊗ₜ (vac (𝕜 := K) ⊗ₜ b)) (x ⊗ₜ (y ⊗ₜ z)) =
      x ⊗ₜ (y ⊗ₜ (pairFlowModule (K := K) p fun _ => (α : ℤ)).mod.act n b z) := by
  refine (VertexSuperModule.tensor_act_inr (flowBundled (0 : Fin 1) ![α] Ψ ρ₁).sign
    ((weylBundled Ψ ρ₂).tensor (pairFlowModule (K := K) p fun _ => (α : ℤ))).mod n (ModeLocalization.proj_vac_tmul hb) x
      (y ⊗ₜ z)).trans (congrArg₂ (· ⊗ₜ ·) rfl ?_)
  exact (VertexSuperModule.tensor_act_inr (weylModuleSign Ψ ρ₂)
    (pairFlowModule (K := K) p fun _ => (α : ℤ)).mod n hb y z).trans (congrArg₂ (· ⊗ₜ ·) rfl rfl)

/-- The modes of `1 ⊗ 1 ⊗ b` for an even `b` are `1 ⊗ 1 ⊗ b₍ₙ₎`. -/
theorem rowBundled_act_vac_vac {b : FreePairs K p} (hb : proj (𝕜 := K) Parity.even b = b) (n : ℤ) :
    (rowBundled Ψ ρ₂ α ρ₁).mod.act n (vac (𝕜 := K) ⊗ₜ (vac (𝕜 := K) ⊗ₜ b)) =
      LinearMap.lTensor _ (LinearMap.lTensor _ ((pairFlowModule (K := K) p fun _ => (α : ℤ)).mod.act n b)) :=
  tensor_tensor_ext fun x y z => (rowBundled_act_vac_vac_tmul hb n x y z).trans (by
    erw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
    rfl)

variable (p₀ Ψ) in
/-- The twist data of the free fields and of the pairs have the same length. -/
theorem length_rowData : (rowData (p := p) p₀ Ψ α).length = (yData (K := K) p fun _ => α).length := by
  simp [rowData]

/-- **The operators of the twist data of the free fields** are the operators `1 ⊗ 1 ⊗ y_c(-m-1)` of the pairs. -/
theorem towerE_rowData (j : Fin (rowData p₀ Ψ α).length) :
    ModeLocalization.towerE (rowData p₀ Ψ α) (rowBundled Ψ ρ₂ α ρ₁) j =
      LinearMap.lTensor _ (LinearMap.lTensor _ (ModeLocalization.towerE (yData (K := K) p fun _ => α)
        (pairFlowModule (K := K) p fun _ => (α : ℤ)) (j.cast (length_rowData p₀ Ψ)))) := by
  have e : (rowData p₀ Ψ α).get j = ModeLocalization.TwistDatum.inr (HookReduction p₀ (0 : Fin 1) Ψ)
      (ModeLocalization.TwistDatum.inr (VGl p Ψ) ((yData (K := K) p fun _ => α).get (j.cast (length_rowData p₀ Ψ)))) :=
        by
    simp [rowData, List.get_eq_getElem]
  rw [ModeLocalization.towerE, e]
  exact rowBundled_act_vac_vac ((yData (K := K) p fun _ => α).get _).even _

/-- **The twist of the free fields does not annihilate `e^{-1} u`** if the modes `x_c(m)` of the pairs, for even `c`
and `0 ≤ m < α`, annihilate `u ≠ 0`: these modes are dual to the operators `y_c(-m-1)` of the data and locally nilpotent
(`ModeLocalization.towerDiv_one_ne_zero`). -/
theorem towerDiv_rowData_ne_zero {u : (rowBundled Ψ ρ₂ α ρ₁).carrier}
    (hu : ∀ c, p c = Parity.even → ∀ m : ℕ, m < α →
      LinearMap.lTensor _ (LinearMap.lTensor _ (Voa.op (pairOPE K p) (.inl c) (m : ℤ))) u = 0) (hu0 : u ≠ 0) :
    ModeLocalization.towerDiv (rowData p₀ Ψ α) (rowBundled Ψ ρ₂ α ρ₁) 1 u ≠ 0 := by
  have T : IsPairTower p (fun _ => (α : ℤ)) (yData (K := K) p fun _ => α) := yTower (p := p) fun _ => α
  let e : Fin (rowData (p := p) p₀ Ψ α).length → Fin (yData (K := K) p fun _ => α).length :=
    Fin.cast (length_rowData p₀ Ψ)
  have hx : ∀ i, proj (𝕜 := K) Parity.even (Voa.gen (pairOPE K p) (.inl (T.c (e i)))) =
      Voa.gen (pairOPE K p) (.inl (T.c (e i))) := fun i => by
    have h := Voa.gen_homog (pairOPE K p) (.inl (T.c (e i)))
    rwa [show (pairOPE K p).par (.inl (T.c (e i))) = Parity.even from T.even _] at h
  have hD : ∀ i, (rowBundled Ψ ρ₂ α ρ₁).mod.act ((T.m (e i) : ℤ) - α)
      (vac (𝕜 := K) ⊗ₜ (vac (𝕜 := K) ⊗ₜ Voa.gen (pairOPE K p) (.inl (T.c (e i))))) =
        LinearMap.lTensor _ (LinearMap.lTensor _ (Voa.op (pairOPE K p) (.inl (T.c (e i))) (T.m (e i)))) := fun i => by
    rw [rowBundled_act_vac_vac (hx i), T.act_inl]
    rfl
  refine ModeLocalization.towerDiv_one_ne_zero (rowData p₀ Ψ α) (rowBundled Ψ ρ₂ α ρ₁) (fun i => (T.m (e i) : ℤ) - α)
    (fun i => vac (𝕜 := K) ⊗ₜ (vac (𝕜 := K) ⊗ₜ Voa.gen (pairOPE K p) (.inl (T.c (e i)))))
    (fun i j => if i = j then 1 else 0) (fun i j => ?_) (fun i => ite_eq_left rfl) (fun i j hij => ite_eq_right hij)
    (fun i x => ?_) u (fun i => ?_) hu0
  · -- the modes `x_c(m)` are dual to the operators of the data
    have h := T.act_inl_mul_towerE (e i) (e j)
    rw [T.act_inl] at h
    have hij : (if e i = e j then (1 : K) else 0) = if i = j then 1 else 0 := by
      by_cases hij : i = j
      · rw [ite_eq_left hij, ite_eq_left (congrArg e hij)]
      · rw [ite_eq_right hij, ite_eq_right fun h => hij (Fin.cast_injective _ h)]
    rw [hij] at h
    rw [hD i, towerE_rowData]
    exact lTensor_lTensor_mul_eq h
  · -- the modes `x_c(m)` are locally nilpotent
    rw [hD i]
    exact exists_pow_lTensor_eq_zero (exists_pow_lTensor_eq_zero fun y =>
      exists_pow_op_eq_zero (fun _ _ => rfl) (Int.natCast_nonneg _) y) x
  · rw [hD i]
    exact hu _ (T.even _) _ (by exact_mod_cast T.lt (e i))

end Tower

/-! ### The maps after the twist -/

section Final

variable {Ψ : K} {α : ℕ} {ρ : GlRep K (rowParity (n := 1) p) J} {ρ₁ : GlRep K (rowParity (n := 1) p₀) J₁}
  {ρ₂ : GlRep K p J₂} [IsEmpty I₀] [Finite J] [Finite J₁] [Finite J₂] (hb : ρ.IsBlockPair (rowSplit I I₀) ρ₁ ρ₂)

omit [IsEmpty I₀] [Finite J₁] [Finite J₂] in
/-- The modes of the fields `x_a`, `y_a` of an even pair act on the third factor of the algebra of the free fields. -/
theorem prod_rowPairField_eq {a : I ⊕ I} (ha : proj (𝕜 := K) Parity.even (Voa.gen (pairOPE K p) a) =
    Voa.gen (pairOPE K p) a) (n : ℤ) :
    prod (𝕜 := K) n (rowPairField Ψ ρ₁ ρ₂ a) =
      LinearMap.lTensor _ (LinearMap.lTensor _ (Voa.op (pairOPE K p) a n)) := by
  refine tensor_tensor_ext fun x y z => ?_
  rw [rowPairField, VertexAlgebraTools.tensor_prod_vac_left_even_tmul _ (ModeLocalization.proj_vac_tmul ha),
    VertexAlgebraTools.tensor_prod_vac_left_even_tmul _ ha, Voa.prod_gen]
  rfl

/-- **`rowTheta` vanishes only where the twist of the free field realization vanishes**: it is the twist followed by
injective maps. -/
theorem rowTwist_eq_zero_of_rowTheta {v : (twistFlowModule (0 : Fin 1) rfl Ψ ![α] ρ).carrier}
    (h : rowTheta Ψ hb v = 0) : rowTwist Ψ hb v = 0 := by
  have hrep : Function.Injective ((isFlowShape_one α).flowRepresentative (0 : Fin 1) Ψ ρ₁) := fun a b hab => by
    obtain ⟨a', rfl⟩ := ((isFlowShape_one α).closedFlowClass_bijective (0 : Fin 1) Ψ ρ₁).2 a
    obtain ⟨b', rfl⟩ := ((isFlowShape_one α).closedFlowClass_bijective (0 : Fin 1) Ψ ρ₁).2 b
    rw [IsFlowShape.flowRepresentative_closedFlowClass, IsFlowShape.flowRepresentative_closedFlowClass] at hab
    rw [Subtype.ext hab]
  have h1 := (injective_iff_map_eq_zero _).mp (TensorProduct.map_injective_of_flat_flat _ _ hrep
    (TensorProduct.map_injective_of_flat_flat _ _ (Submodule.injective_subtype (ρ₂.weylModule Ψ))
      (rowPairEquiv (p := p) α).symm.injective)) _ h
  have h2 := (injective_iff_map_eq_zero _).mp (Module.Flat.lTensor_preserves_injective_linearMap _
    (ModeLocalization.twistTensorEquiv (yData (K := K) p fun _ => α) (weylBundled Ψ ρ₂)
      (pairFlowModule (K := K) p fun _ => (α : ℤ))).injective) _ h1
  exact (injective_iff_map_eq_zero _).mp (ModeLocalization.twistTensorEquiv
    ((yData (K := K) p fun _ => α).map (ModeLocalization.TwistDatum.inr (VGl p Ψ))) (flowBundled (0 : Fin 1) ![α] Ψ ρ₁)
      ((weylBundled Ψ ρ₂).tensor (pairFlowModule (K := K) p fun _ => (α : ℤ)))).injective _ h2

end Final

end W1Infinity.BRST.Hook
