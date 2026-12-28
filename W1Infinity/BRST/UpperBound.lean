module

public import W1Infinity.BRST.IrrationalLevel
public import W1Infinity.BRST.TensorEvaluations

/-!
# The upper bound for the coset with `N = M`

Let `Ψ` be irrational. The coset is the commutant of the total currents `D_ab = A_ab + y_a x_b` of `𝔤𝔩(N|L)` in
`V^Ψ(𝔤𝔩(N|L)) ⊗ Sb`, where `A_ab` are the currents of the first factor and `y_a`, `x_a` the symplectic bosons and
fermions of the second factor. This file shows that the coset is not larger than the space of the invariant vectors in
`Sb`.

* `finrank_cornerCoset_le`: the dimension of the space of the vectors of a given conformal weight in the coset is at
  most the dimension of the space of the vectors of this weight in `Sb` that are invariant under `𝔤𝔩(N|L)`.

*Proof.* Let `ε` be the coefficient of the vacuum in `V^Ψ(𝔤𝔩(N|L))`, that is the functional that is one on the vacuum
and zero on the image of the creation operators (`voaCounit`), and let `pr = ε ⊗ id` be the projection to `Sb`
(`prSnd`). It preserves the weights. It vanishes on the images of the zero modes of `A_ab` and commutes with the zero
modes of `y_a x_b`, so it maps the coset to the invariant vectors. It remains to show that `pr` is injective on the
coset. This is true for all vectors that are annihilated by the modes `D_ab₍ₘ₎` with `m ≥ 1` (`eq_zero_of_prSnd`).

Let `f` be such a vector with `pr f = 0`. For a functional `μ` on `Sb` let `f_μ = (id ⊗ μ)f`, a vector in
`V^Ψ(𝔤𝔩(N|L))`. By `eq_zero_of_evalSnd_singular` it is enough to show that `f_μ = 0` if `f_μ` is annihilated by all
modes `A_ab₍ₘ₎` with `m ≥ 1`. Then `f_μ` is a multiple of the vacuum (`vgl_singular`), and the factor is
`ε(f_μ) = μ(pr f) = 0`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra ℚ K]

/-! ### The coefficient of the vacuum -/

section VacCoeff

variable {G : Type*} {D : LinearOPE K G} (h : IsLie D)

/-- The coefficient of the vacuum: the functional that is one on the vacuum and zero on the image of the creation
operators. -/
def voaCounit : D.Voa →ₗ[K] K := h.exists_counit.choose

/-- It is one on the vacuum. -/
theorem voaCounit_vac : voaCounit h (Voa.vac D) = 1 := h.exists_counit.choose_spec.1

/-- It is zero on the image of the creation operators. -/
private theorem voaCounit_op (a : G) {m : ℤ} (hm : m < 0) (v : D.Voa) : voaCounit h (Voa.op D a m v) = 0 :=
  h.exists_counit.choose_spec.2 a m v hm

/-- It vanishes on odd vectors. -/
private theorem voaCounit_odd (v : D.Voa) : voaCounit h (proj (𝕜 := K) Parity.odd v) = 0 := by
  have hv : v ∈ Submodule.span K {v | ∃ l : List (G × ℤ), (∀ x ∈ l, x.2 < 0) ∧ v = Voa.word D l} :=
    Voa.span_word D ▸ Submodule.mem_top
  refine (Submodule.span_le (p := LinearMap.ker (voaCounit h ∘ₗ proj (𝕜 := K) Parity.odd))).mpr ?_ hv
  rintro _ ⟨l, hl, rfl⟩
  change voaCounit h (proj (𝕜 := K) Parity.odd (Voa.word D l)) = 0
  rcases l with _ | ⟨x, l⟩
  · rw [Voa.word_nil, ← Voa.vac_eq, proj_odd_vac, map_zero]
  · by_cases e : Parity.odd = Voa.wordPar D (x :: l)
    · rw [e, Voa.word_homog, Voa.word_cons]
      exact voaCounit_op h _ (hl x List.mem_cons_self) _
    · rw [proj_eq_zero_of_homog e (Voa.word_homog D (x :: l)), map_zero]

/-- It vanishes on the image of the zero modes, if the operator products contain no simple poles proportional to the
vacuum. -/
private theorem voaCounit_zeroMode (hD : ∀ a b, D.simple a b = 0) (a : G) (v : D.Voa) :
    voaCounit h (Voa.op D a 0 v) = 0 := by
  have hv : v ∈ Submodule.span K {v | ∃ l : List (G × ℤ), (∀ x ∈ l, x.2 < 0) ∧ v = Voa.word D l} :=
    Voa.span_word D ▸ Submodule.mem_top
  refine (Submodule.span_le (p := LinearMap.ker (voaCounit h ∘ₗ Voa.op D a 0))).mpr ?_ hv
  rintro _ ⟨l, hl, rfl⟩
  change voaCounit h (Voa.op D a 0 (Voa.word D l)) = 0
  rcases l with _ | ⟨x, l⟩
  · rw [Voa.word_nil, Voa.op_vac D a le_rfl, map_zero]
  · have hx := hl x List.mem_cons_self
    have hc : D.const a x.1 0 x.2 = 0 := by simp [LinearOPE.const, hD]
    rw [Voa.word_cons, Voa.op_op, hc, zero_smul, add_zero, map_add, map_smul, voaCounit_op h _ hx, smul_zero, zero_add,
      map_linComb]
    exact linComb_eq_zero (fun c => voaCounit_op h c (by omega) _) _

end VacCoeff

/-! ### The projection to the second tensor factor -/

section Projection

variable {G₁ G₂ : Type*} {D₁ : LinearOPE K G₁} {D₂ : LinearOPE K G₂} (h : IsLie D₁)

/-- The projection `a ⊗ b ↦ ε(a) b`, where `ε` is the coefficient of the vacuum. -/
def prSnd : D₁.Voa ⊗[K] D₂.Voa →ₗ[K] D₂.Voa := evalFst (voaCounit h)

/-- The value of the projection on a product. -/
theorem prSnd_tmul (a : D₁.Voa) (b : D₂.Voa) : prSnd h (a ⊗ₜ b) = voaCounit h a • b := rfl

/-- The projection commutes with the modes of the second factor. -/
private theorem prSnd_right {q : Parity} {b : D₂.Voa} (hb : proj (𝕜 := K) q b = b) (m : ℤ) (t : D₁.Voa ⊗[K] D₂.Voa) :
    prSnd h (prod (𝕜 := K) m (vac (𝕜 := K) ⊗ₜ b) t) = prod (𝕜 := K) m b (prSnd h t) := by
  -- the coefficient of the vacuum is a linear form on the even vectors
  have h1 : voaCounit h ∘ₗ proj (𝕜 := K) Parity.even = voaCounit h := LinearMap.ext fun v => by
    conv_rhs => rw [← proj_add (𝕜 := K) v, map_add, voaCounit_odd, add_zero]
    rfl
  have h2 := evalFst_prod_inr (voaCounit h) Parity.even hb m t
  rw [h1, Parity.koszulSign_even_left, one_smul] at h2
  exact h2

/-- The projection vanishes on the image of the creation operators of the first factor. -/
private theorem prSnd_left_neg (a : G₁) {m : ℤ} (hm : m < 0) (t : D₁.Voa ⊗[K] D₂.Voa) :
    prSnd h (prod (𝕜 := K) m (Voa.gen D₁ a ⊗ₜ vac (𝕜 := K)) t) = 0 := by
  induction t using TensorProduct.inductionOn with
  | tmul c d =>
    rw [CosetInvariants.tensor_prod_vac_right_tmul, prSnd_tmul, Voa.prod_gen, voaCounit_op h a hm, zero_smul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

/-- The projection vanishes on the image of the zero modes of the first factor. -/
private theorem prSnd_left_zero (hD : ∀ a b, D₁.simple a b = 0) (a : G₁) (t : D₁.Voa ⊗[K] D₂.Voa) :
    prSnd h (prod (𝕜 := K) 0 (Voa.gen D₁ a ⊗ₜ vac (𝕜 := K)) t) = 0 := by
  induction t using TensorProduct.inductionOn with
  | tmul c d =>
    rw [CosetInvariants.tensor_prod_vac_right_tmul, prSnd_tmul, Voa.prod_gen, voaCounit_zeroMode h hD, zero_smul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

/-- The projection preserves the weights. -/
private theorem prSnd_mem_wtSpace (w₁ : Weight D₁) (w₂ : Weight D₂) (hw : w₁.scale = w₂.scale) {n : ℕ}
    {v : (D₁.sum D₂).Voa} (hv : v ∈ (w₁.sum w₂ hw).wtSpace n) : prSnd h (toTensor D₁ D₂ v) ∈ w₂.wtSpace n := by
  have : CharZero K := algebraRat.charZero K
  rw [Weight.wtSpace_eq_span] at hv
  refine (Submodule.span_le (p := (w₂.wtSpace n).comap (prSnd h ∘ₗ (toTensor D₁ D₂).toLinearMap))).mpr ?_ hv
  rintro _ ⟨l, ⟨hl, hn⟩, rfl⟩
  change prSnd h (toTensor D₁ D₂ (Voa.word _ l)) ∈ w₂.wtSpace n
  rw [w₂.mem_wtSpace, show (n : K) = ((wordDeg (w₁.sum w₂ hw).deg l : ℤ) : K) by rw [hn, Int.cast_natCast]]
  clear hv hn
  induction l with
  | nil =>
    rw [Voa.word_nil, ← Voa.vac_eq, VertexAlgHom.map_vac, wordDeg_nil, Int.cast_zero, zero_smul]
    change w₂.energy (prSnd h (vac (𝕜 := K) ⊗ₜ vac (𝕜 := K))) = 0
    rw [prSnd_tmul, map_smul]
    exact (congrArg _ w₂.energy_vac).trans (smul_zero _)
  | cons x l ih =>
    obtain ⟨a | b, m⟩ := x
    · rw [Voa.word_cons, ← Voa.prod_gen, VertexAlgHom.map_prod, toTensor_inl,
        prSnd_left_neg h a (hl _ List.mem_cons_self), map_zero, smul_zero]
    · rw [Voa.word_cons, ← Voa.prod_gen, VertexAlgHom.map_prod, toTensor_inr, prSnd_right h (Voa.gen_homog D₂ b),
        Voa.prod_gen, w₂.energy_op, ih fun y hy => hl y (List.mem_cons_of_mem _ hy), map_smul, ← add_smul, wordDeg_cons,
        Int.cast_add]
      congr 3
      simp only [Weight.deg, Weight.sum, hw, Sum.elim_inr]

/-- The coefficient of the vacuum in a partial evaluation in the second factor. -/
private theorem voaCounit_evalSnd (μ : D₂.Voa →ₗ[K] K) (t : D₁.Voa ⊗[K] D₂.Voa) :
    voaCounit h (evalSnd μ t) = μ (prSnd h t) := by
  induction t using TensorProduct.inductionOn with
  | tmul a b => rw [evalSnd_tmul, prSnd_tmul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

end Projection

/-! ### The bound -/

section Bound

variable {I : Type*} [Fintype I] [DecidableEq I] {p : I → Parity} {Ψ : K} (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ)

include hΨ in
/-- **The projection to `Sb` is injective** on the vectors that are annihilated by the positive modes of the total
currents. -/
private theorem eq_zero_of_prSnd {t : Matter p Ψ}
    (ht : ∀ x (n : ℕ), prod (𝕜 := K) ((n : ℤ) + 1) (totalCurrent p Ψ x) t = 0)
    (h0 : prSnd (glOPE_isLie p (Ψ - sdim K p) 1) t = 0) : t = 0 := by
  have hB : ∀ x : I × I, bilinear K (Voa.gen (pairOPE K p)) x ∈ (pairWeight p).wtSpace 2 := fun x =>
    (pairWeight p).prod_mem_wtSpace ((pairWeight p).mem_wtSpace.mpr ((pairWeight p).energy_gen (.inr x.1)))
      ((pairWeight p).mem_wtSpace.mpr ((pairWeight p).energy_gen (.inl x.2))) (by simp [pairWeight])
  refine eq_zero_of_evalSnd_singular (pairWeight p) rfl (bilinear_homog (gen_hasOPE (pairOPE K p))) hB ht fun μ hμ => ?_
  -- the partial evaluation is a multiple of the vacuum, and the factor is zero
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (vgl_singular hΨ hμ)
  have h1 := voaCounit_evalSnd (glOPE_isLie p (Ψ - sdim K p) 1) μ t
  rw [h0, map_zero, ← hc, map_smul, voaCounit_vac, smul_eq_mul, mul_one] at h1
  rw [← hc, h1, zero_smul]

/-- The projection maps the coset to the invariants. -/
private theorem prSnd_mem_pairInv {t : Matter p Ψ} (ht : t ∈ (cornerCoset p Ψ).carrier) :
    prSnd (glOPE_isLie p (Ψ - sdim K p) 1) t ∈ pairInv K p := by
  rw [mem_pairInv]
  intro x
  have h := congrArg (prSnd (glOPE_isLie p (Ψ - sdim K p) 1)) (mem_commutant.mp ht x 0)
  rwa [Nat.cast_zero, totalCurrent, map_add, LinearMap.add_apply, map_add, prSnd_left_zero _ (fun _ _ => rfl), zero_add,
    prSnd_right _ (bilinear_homog (gen_hasOPE (pairOPE K p)) x), map_zero] at h

/-- **The upper bound for the coset with `N = M`.** For irrational `Ψ` the dimension of the space of the vectors of the
weight `w/2` in the coset is at most the dimension of the space of the vectors of this weight in `Sb` that are invariant
under `𝔤𝔩(N|L)`. -/
theorem finrank_cornerCoset_le (p : I → Parity) {Ψ : K} (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ) (w : ℕ) :
    Module.finrank K ↥((cornerCoset p Ψ).carrier ⊓ matterWt p Ψ w) ≤
      Module.finrank K ↥(pairInv K p ⊓ (pairWeight p).wtSpace w) := by
  have : CharZero K := algebraRat.charZero K
  have := (pairWeight (R := K) p).finite_wtSpace (fun _ => Nat.one_pos) Nat.zero_lt_two w
  have : Module.Finite K ↥(pairInv K p ⊓ (pairWeight p).wtSpace w) :=
    Submodule.finiteDimensional_of_le inf_le_right
  have hf : ∀ t ∈ (cornerCoset p Ψ).carrier ⊓ matterWt p Ψ w,
      prSnd (glOPE_isLie p (Ψ - sdim K p) 1) t ∈ pairInv K p ⊓ (pairWeight p).wtSpace w := by
    rintro _ ⟨ht, v, hv, rfl⟩
    exact ⟨prSnd_mem_pairInv ht, prSnd_mem_wtSpace _ _ _ _ hv⟩
  refine LinearMap.finrank_le_finrank_of_injective (f := LinearMap.restrict _ hf)
    ((injective_iff_map_eq_zero _).mpr fun t ht => Subtype.ext ?_)
  exact eq_zero_of_prSnd hΨ (fun x n => by exact_mod_cast mem_commutant.mp t.2.1 x (n + 1)) (congrArg Subtype.val ht)

end Bound

end W1Infinity.BRST
