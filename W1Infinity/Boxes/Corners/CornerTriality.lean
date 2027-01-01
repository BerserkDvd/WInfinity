module

public import W1Infinity.Boxes.Corners.CornerQuotients
public import W1Infinity.Truncation

import Mathlib.Tactic.FieldSimp
import W1Infinity.StressWeights

/-!
# Triality of the corner algebras

Let `ε₁ + ε₂ + ε₃ = 0`, and let `ε₁`, `ε₂` be linearly independent over `ℚ`. In terms of `Ψ = -ε₂/ε₁` this means that
`Ψ` is not rational (`linearIndependent_iff_forall_ne`).

* `exists_triality_corner`: **a simultaneous permutation of the parameters `ε₁, ε₂, ε₃` and of the numbers `N₁, N₂,
  N₃` gives an isomorphic corner algebra.** The isomorphism maps `J`, `T`, `V` to `J`, `T`, `V`.
* `centralCharge_corner`: the central charge of `Y_{N₁N₂N₃}` is the function `c_{L,M,N}[Ψ]` of Gaiotto and Rapčák,
  arXiv:1703.00982, for `(L, M, N) = (N₁, N₂, N₃)`. This holds for all `ε₁, ε₂, ε₃ ≠ 0`. A shorter form is `c = X(X² +
  σ₂)/σ₃`, `X = N₁ε₁ + N₂ε₂ + N₃ε₃` (`sigma₃_mul_centralCharge_corner`).
* `exists_corner_equiv_wN`: `Y_{0,0,N}` is the algebra `W_N` together with its `U(1)` current.

*Proof of triality.* The isomorphism of `W_{1+∞}` with permuted parameters (`triality`) fixes the level and the stress
tensor, so it preserves the conformal weight. It maps the kernel of one realization to an ideal. The two kernels have
the same smallest weight `(N₁+1)(N₂+1)(N₃+1)`, and an ideal is determined by its smallest weight
(`IsIdeal.eq_boxIdeal`): the boxes `b` with `σ₃ψ + h_b = 0` lie on a line in the direction `(1,1,1)`, and on this line
the number `(b₁+1)(b₂+1)(b₃+1)` is strictly increasing. So the kernels correspond to each other
(`comap_boxIdeal_of_stress`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open VertexAlgebraTools GeneratingFunctions W1Infinity.Fock VertexSuperAlgebra

/-! ### The central charge -/

section CentralCharge

variable {K : Type*} [Field K] (ε₁ ε₂ ε₃ : Kˣ) (h : (ε₁ : K) + ε₂ + ε₃ = 0) (L M N : ℕ)

include h in
/-- The central charge of `Y_{L,M,N}` in terms of `X = Lε₁ + Mε₂ + Nε₃`: `c = X(X² + σ₂)/σ₃`. -/
theorem sigma₃_mul_centralCharge_corner : sigma₃ (ε₁ : K) ε₂ * centralCharge (ε₁ : K) ε₂ (cornerLevel ε₁ ε₂ ε₃ L M N) =
    (L * ε₁ + M * ε₂ + N * ε₃) * ((L * ε₁ + M * ε₂ + N * ε₃) ^ 2 + sigma₂ (ε₁ : K) ε₂) := by
  -- `X = -σ₃ψ`
  rw [← neg_eq_iff_eq_neg.mpr (sigma₃_mul_cornerLevel ε₁ ε₂ ε₃ h L M N), centralCharge]
  ring

include h in
/-- **The central charge of `Y_{L,M,N}[Ψ]`**, `Ψ = -ε₂/ε₁`. The right hand side is the function `c_{L,M,N}[Ψ]` of
Gaiotto and Rapčák, as it is written in the appendix "General central charge" of arXiv:1703.00982. -/
theorem centralCharge_corner {Ψ : K} (hΨ : Ψ = -ε₂ / ε₁) :
    centralCharge (ε₁ : K) ε₂ (cornerLevel ε₁ ε₂ ε₃ L M N) =
      Ψ⁻¹ * ((L - N) * ((L - N) ^ 2 - 1)) + Ψ * ((M - N) * ((M - N) ^ 2 - 1)) +
        (Ψ - 1)⁻¹ * ((M - L) * ((M - L) ^ 2 - 1)) + (2 * N + M - 3 * L) * (N - M) ^ 2 + L - N := by
  have h1 := sigma₃_mul_centralCharge_corner ε₁ ε₂ ε₃ h L M N
  have h3 : (ε₃ : K) = -(ε₁ + ε₂) := by linear_combination h
  have e₁ := ε₁.ne_zero
  have e₂ := ε₂.ne_zero
  have e₃ : (ε₁ + ε₂ : K) ≠ 0 := fun h4 => ε₃.ne_zero (by rw [h3, h4, neg_zero])
  have h4 : Ψ - 1 = -(ε₁ + ε₂) / ε₁ := by rw [hΨ]; field_simp; ring
  have h5 : sigma₃ (ε₁ : K) ε₂ ≠ 0 := by
    unfold sigma₃ eps₃
    exact mul_ne_zero (mul_ne_zero e₁ e₂) fun h6 => e₃ (by linear_combination -h6)
  refine mul_left_cancel₀ h5 (h1.trans ?_)
  rw [h4, hΨ, h3]
  unfold sigma₃ sigma₂ eps₃
  field_simp
  ring

/-- The parameters `ε₁`, `ε₂` are linearly independent over `ℚ` if and only if `Ψ = -ε₂/ε₁` is not a rational number. -/
theorem linearIndependent_iff_forall_ne [CharZero K] {Ψ : K} (hΨ : Ψ = -ε₂ / ε₁) :
    LinearIndependent ℚ ![(ε₁ : K), ε₂] ↔ ∀ q : ℚ, (q : K) ≠ Ψ := by
  rw [LinearIndependent.pair_iff' ε₁.ne_zero]
  refine (Equiv.neg ℚ).forall_congr fun q => not_congr ?_
  rw [hΨ, eq_div_iff ε₁.ne_zero, Equiv.neg_apply, Rat.cast_neg, neg_mul, neg_inj, Rat.smul_def]

end CentralCharge

/-! ### The algebras `W_N` -/

section WN

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ ε₃ : Kˣ} (h : (ε₁ : K) + ε₂ + ε₃ = 0)
  (hε : LinearIndependent ℚ ![(ε₁ : K), ε₂])

include hε in
/-- `Y_{0,0,N}` is the algebra `W_N` together with its `U(1)` current, which is realized in `N` free bosons by the Miura
transformation. -/
theorem exists_corner_equiv_wN (N : ℕ) :
    ∃ φ : VertexAlgHom K (YAlgebra ε₁ ε₂ ε₃ h 0 0 N) (FreeBosons K N (level₃ ε₁ ε₂)),
      Function.Injective φ ∧ LinearMap.range φ.toLinearMap = (wN ε₁ ε₂ N).carrier ∧
      ∀ s, φ (toY ε₁ ε₂ ε₃ h 0 0 N (gen (ε₁ : K) ε₂ _ s)) = toFock ε₁ ε₂ N (gen (ε₁ : K) ε₂ _ s) := by
  obtain ⟨χ, hχ, hgen, _, hker⟩ := exists_hom_corner h hε (N₁ := 0) (N₂ := 0) (N₃ := N) (ψ := N * level₃ ε₁ ε₂) (by
    simp only [sigma₃, eps₃, boxWeight, Matrix.cons_val, Nat.cast_zero, zero_mul, zero_add]
    linear_combination (N * (-ε₁ - ε₂) : K) * mul_level₃ ε₁ ε₂)
  -- the realizations in the bosons of the third kind and in `N` bosons have the same kernel
  have hk : LinearMap.ker χ.toLinearMap = LinearMap.ker (toFock ε₁ ε₂ N).toLinearMap :=
    hker.trans (ker_toBosons₃ ε₁ ε₂ hε N).symm
  obtain ⟨φ, hφ⟩ := exists_hom_of_ker_le hχ hk.le
  refine ⟨φ, (injective_iff_map_eq_zero φ).mpr fun y hy => ?_, le_antisymm ?_ ?_, fun s => ?_⟩
  · obtain ⟨x, rfl⟩ := hχ y
    exact hk.ge ((hφ x).symm.trans hy)
  · rintro _ ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := hχ y
    exact ⟨x, trivial, (hφ x).symm⟩
  · rintro _ ⟨x, _, rfl⟩
    exact ⟨χ x, hφ x⟩
  · rw [← hgen, hφ]

end WN

/-! ### Triality -/

section Triality

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- An ideal is determined by the level and by the smallest conformal weight of its vectors: if this is the weight of
the cuboid with the corner `b`, where `σ₃ψ + h_b = 0`, then it is the ideal of the box `b`. -/
theorem IsIdeal.eq_boxIdeal {ε₁ ε₂ ψ : K} (hε : LinearIndependent ℚ ![ε₁, ε₂]) {I : Submodule K (W1Inf K ε₁ ε₂ ψ)}
    (hI : IsIdeal I) {b : Box} (hb : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b = 0)
    (h1 : ∀ n : ℕ, n < (b 0 + 1) * (b 1 + 1) * (b 2 + 1) → I ⊓ wt K ε₁ ε₂ ψ n = ⊥)
    (h2 : I ⊓ wt K ε₁ ε₂ ψ ((b 0 + 1) * (b 1 + 1) * (b 2 + 1) : ℕ) ≠ ⊥) : I = boxIdeal hε ψ b := by
  have hlt : ∀ {c c' : Box}, (∀ i, c i < c' i) →
      (c 0 + 1) * (c 1 + 1) * (c 2 + 1) < (c' 0 + 1) * (c' 1 + 1) * (c' 2 + 1) := fun h =>
    Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.succ_lt_succ (h 0)) (Nat.succ_lt_succ (h 1))) (Nat.succ_lt_succ (h 2))
  rcases (isIdeal_iff hε).mp hI with rfl | rfl | ⟨c, hc, rfl⟩
  · exact absurd (bot_inf_eq _) h2
  · have h3 : vac (𝕜 := K) ∈ (⊤ : Submodule K (W1Inf K ε₁ ε₂ ψ)) ⊓ wt K ε₁ ε₂ ψ (0 : ℕ) :=
      ⟨Submodule.mem_top, vac_mem_wt⟩
    rw [h1 0 (by positivity)] at h3
    exact absurd ((Submodule.mem_bot K).mp h3) vac_ne_zero
  · -- `c` lies on the line of `b`, and `h1`, `h2` exclude the boxes before and after `b`
    rcases eq_or_forall_lt_of_boxWeight_eq hε (b := c) (b' := b) (by linear_combination hc - hb) with rfl | h3 | h3
    · rfl
    · have h4 := h1 _ (hlt h3)
      rw [boxIdeal_inf_wt_eq_span hε, Submodule.span_singleton_eq_bot, ← boxBasis_apply] at h4
      exact absurd h4 ((boxBasis hε ψ).ne_zero _)
    · exact absurd (boxIdeal_inf_wt_eq_bot hε (hlt h3)) h2

/-- **Isomorphisms and the ideals of boxes.** Let `e` be an isomorphism between two algebras `W_{1+∞}` that maps the
stress tensor to the stress tensor. Let `b`, `b'` be boxes with `σ₃ψ + h_b = 0` and `σ₃'ψ' + h'_{b'} = 0`, for which the
number `(b₁+1)(b₂+1)(b₃+1)` is the same. Then the preimage of the ideal of `b` is the ideal of `b'`. -/
theorem comap_boxIdeal_of_stress {ε₁ ε₂ ψ ε₁' ε₂' ψ' : K} (hε : LinearIndependent ℚ ![ε₁, ε₂])
    (hε' : LinearIndependent ℚ ![ε₁', ε₂']) {e : VertexAlgEquiv K (W1Inf K ε₁' ε₂' ψ') (W1Inf K ε₁ ε₂ ψ)}
    (he : e (stress ε₁' ε₂' ψ') = stress ε₁ ε₂ ψ) {b b' : Box} (hb : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b = 0)
    (hb' : sigma₃ ε₁' ε₂' * ψ' + boxWeight ε₁' ε₂' b' = 0)
    (hS : (b' 0 + 1) * (b' 1 + 1) * (b' 2 + 1) = (b 0 + 1) * (b 1 + 1) * (b 2 + 1)) :
    (boxIdeal hε ψ b).comap e.hom.toLinearMap = boxIdeal hε' ψ' b' := by
  -- `e` preserves the conformal weight
  have he' : e.symm (stress ε₁ ε₂ ψ) = stress ε₁' ε₂' ψ' := by rw [← he, VertexAlgEquiv.symm_apply_apply]
  have hwt : ∀ n : ℕ, (wt K ε₁ ε₂ ψ n).comap e.hom.toLinearMap = wt K ε₁' ε₂' ψ' n := fun n => by
    refine le_antisymm (fun x hx => ?_) fun x hx => map_mem_wt_of_stress (φ := e.hom) he hx
    have h := map_mem_wt_of_stress (φ := e.symm.hom) he' (Submodule.mem_comap.mp hx)
    exact e.symm_apply_apply x ▸ h
  have key : ∀ n : ℕ, (boxIdeal hε ψ b).comap e.hom.toLinearMap ⊓ wt K ε₁' ε₂' ψ' n = ⊥ ↔
      boxIdeal hε ψ b ⊓ wt K ε₁ ε₂ ψ n = ⊥ := fun n => by
    rw [← hwt, ← Submodule.comap_inf]
    exact map_eq_bot_iff (Submodule.orderIsoMapComap e.toLinearEquiv).symm
  refine IsIdeal.eq_boxIdeal hε' (isIdeal_comap _ (isIdeal_boxIdeal hε hb)) hb' (fun n hn => ?_) fun h => ?_
  · exact (key n).mpr (boxIdeal_inf_wt_eq_bot hε (hS ▸ hn))
  · rw [hS, key, boxIdeal_inf_wt_eq_span, Submodule.span_singleton_eq_bot, ← boxBasis_apply] at h
    exact (boxBasis hε ψ).ne_zero _ h

/-- Any two of three numbers with the sum zero are linearly independent over `ℚ` if the first two are. -/
theorem linearIndependent_perm {ε : Fin 3 → K} (h : ∑ i, ε i = 0) (hε : LinearIndependent ℚ ![ε 0, ε 1])
    (π : Equiv.Perm (Fin 3)) : LinearIndependent ℚ ![ε (π 0), ε (π 1)] := by
  have h2 : ε 2 = -ε 0 - ε 1 := by rw [Fin.sum_univ_three] at h; linear_combination h
  -- the condition in symmetric form: `∑ qᵢεᵢ = 0` only if `q₁ = q₂ = q₃`
  have key : ∀ q : Fin 3 → ℚ, ∑ i, q i • ε i = 0 → ∀ i, q i = q 2 := fun q hq i => by
    have h1 := LinearIndependent.pair_iff.mp hε (q 0 - q 2) (q 1 - q 2) (by
      rw [← hq, Fin.sum_univ_three, h2]
      module)
    fin_cases i
    exacts [sub_eq_zero.mp h1.1, sub_eq_zero.mp h1.2, rfl]
  refine LinearIndependent.pair_iff.mpr fun s t hst => ?_
  have h1 := key (![s, t, 0] ∘ π.symm) (by
    rw [← Equiv.sum_comp π]
    simpa [Fin.sum_univ_three] using hst)
  have h3 := fun i => (h1 (π i)).trans (h1 (π 2)).symm
  exact ⟨by simpa using h3 0, by simpa using h3 1⟩

omit [Algebra ℚ K] in
/-- The weight of a box, in symmetric form. -/
theorem boxWeight_eq_sum {ε : Fin 3 → K} (h : ε 0 + ε 1 + ε 2 = 0) (N : Fin 3 → ℕ) :
    boxWeight (ε 0) (ε 1) ![N 0, N 1, N 2] = ∑ i, N i * ε i := by
  rw [Fin.sum_univ_three]
  simp only [boxWeight, eps₃, Matrix.cons_val]
  linear_combination (-(N 2 : K)) * h

/-- **Triality of the corner algebras**: for every permutation `π` of `{1, 2, 3}` a simultaneous permutation of the
parameters `ε₁, ε₂, ε₃` and of the numbers `N₁, N₂, N₃` gives an isomorphic algebra. The isomorphism maps `J`, `T`,
`V` to `J`, `T`, `V`. -/
theorem exists_triality_corner {ε : Fin 3 → Kˣ} (h : (ε 0 : K) + ε 1 + ε 2 = 0)
    (hε : LinearIndependent ℚ ![(ε 0 : K), ε 1]) (N : Fin 3 → ℕ) (π : Equiv.Perm (Fin 3))
    (h' : (ε (π 0) : K) + ε (π 1) + ε (π 2) = 0) :
    ∃ e : VertexAlgEquiv K (YAlgebra (ε (π 0)) (ε (π 1)) (ε (π 2)) h' (N (π 0)) (N (π 1)) (N (π 2)))
        (YAlgebra (ε 0) (ε 1) (ε 2) h (N 0) (N 1) (N 2)),
      ∀ i, e (toY (ε (π 0)) (ε (π 1)) (ε (π 2)) h' (N (π 0)) (N (π 1)) (N (π 2)) (lowSpin _ _ _ i)) =
        toY (ε 0) (ε 1) (ε 2) h (N 0) (N 1) (N 2) (lowSpin _ _ _ i) := by
  have hsum : ∑ i, (ε i : K) = 0 := by rw [Fin.sum_univ_three]; exact h
  have hε' := linearIndependent_perm (ε := fun i => (ε i : K)) hsum hε π
  -- both algebras have the same level `ψ`, and their kernels have the same smallest weight
  have hN := sigma₃_mul_cornerLevel_add (ε 0) (ε 1) (ε 2) h (N 0) (N 1) (N 2)
  set ψ := cornerLevel (ε 0) (ε 1) (ε 2) (N 0) (N 1) (N 2)
  have hN' : sigma₃ (ε (π 0) : K) (ε (π 1)) * ψ +
      boxWeight (ε (π 0) : K) (ε (π 1)) ![N (π 0), N (π 1), N (π 2)] = 0 := by
    rw [sigma₃_perm (fun i => (ε i : K)) hsum, boxWeight_eq_sum (ε := fun i => (ε (π i) : K)) h' fun i => N (π i),
      Equiv.sum_comp π fun i => (N i * ε i : K), ← boxWeight_eq_sum (ε := fun i => (ε i : K)) h N]
    exact hN
  have hS : (N (π 0) + 1) * (N (π 1) + 1) * (N (π 2) + 1) = (N 0 + 1) * (N 1 + 1) * (N 2 + 1) := by
    have h1 := Equiv.prod_comp π fun i => N i + 1
    rwa [Fin.prod_univ_three, Fin.prod_univ_three] at h1
  obtain ⟨φ, hφ, _, hlow, hker⟩ := exists_hom_corner h hε hN
  obtain ⟨φ', hφ', _, hlow', hker'⟩ := exists_hom_corner h' hε' hN'
  -- the triality isomorphism of `W_{1+∞}` maps one kernel to the other
  let τ := triality (fun i => (ε i : K)) hsum π ψ
  have hτ : ∀ i, τ (lowSpin _ _ _ i) = lowSpin _ _ _ i := triality_lowSpin (fun i => (ε i : K)) hsum π ψ
  have key := comap_boxIdeal_of_stress hε hε' (hτ 1) hN hN' hS
  obtain ⟨e, he⟩ := exists_equiv_of_ker_eq hφ' (χ := φ.comp τ.hom) (hφ.comp τ.toLinearEquiv.surjective)
    (hker'.trans (key.symm.trans (congrArg _ hker.symm)))
  refine ⟨e, fun i => ?_⟩
  rw [← hlow', he, ← hlow]
  exact congrArg φ (hτ i)

end Triality

end W1Infinity.W1Inf
