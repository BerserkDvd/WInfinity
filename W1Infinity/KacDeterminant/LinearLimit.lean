module

public import W1Infinity.KacDeterminant.Factorization

/-!
# Null vectors on the plane `ε₃ = 0` and at `ε₁ = ε₂ = 0`

The product formula `D_d = c_d ∏_{b ∈ S} f_b` (`exists_vacDet_eq`) is an identity of polynomials, so it can be evaluated
at points with `σ₃ = 0`, where the splitting over `ℚ(ε₁, ε₂)` says nothing.

* `rad_inf_wt_eq_bot_iff_of_eps₃_eq_zero`: **the linear `W_{1+∞}`.** Let `ε₃ = 0`, that is `ε₂ = -ε₁`, with
  `ε₁ = a ≠ 0`, and let `c = a²ψ`, the central charge. There is a nonzero null vector of weight `n` if and only if
  `c = N` with an integer `N ≥ 0` and `n ≥ N + 1`, or `c = -N` with an integer `N > 0` and `n ≥ (N + 1)²`.
* `exists_mem_rad_ne_zero_iff_of_eps₃_eq_zero`: so on this plane `W_{1+∞}` has null vectors if and only if `c` is an
  integer. Both are known for the differential operators on the circle: Kac–Radul, arXiv:hep-th/9308153, hep-th/9512150,
  Awata–Fukuma–Matsuo–Odake, hep-th/9405093, Frenkel–Kac–Radul–Wang, hep-th/9405121, and Linshaw, arXiv:0811.4067.
* `rad_inf_wt_eq_bot_iff_of_eps_eq_zero`: at `ε₁ = ε₂ = 0`, `ψ ≠ 0` null vectors exist exactly in the weights `n ≥ 6`.

The planes `ε₁ = 0` and `ε₂ = 0` are the images of the plane `ε₃ = 0` under triality, which changes `D_d` by a unit
(`exists_unit_paramHom_vacDet_perm`). The statements for them are not formalized here.

*Proof.* At `ε₃ = 0` the factor `f_b` of a box `b` with a zero coordinate is `ψ` for `b = 0`, `N - c` for `b = (0,0,N)`,
`-(N + c)` for `b = (N,N,0)`, `N ≥ 1`, and a nonzero number for all other boxes. The boxes `(0,0,N)` and `(N,N,0)` have
`(b₁+1)(b₂+1)(b₃+1) = N + 1` and `(N + 1)²`. At `ε₁ = ε₂ = 0` the factor `f_b` is zero exactly for the boxes whose three
coordinates are different, and the smallest of them is `(0,1,2)`, with `(b₁+1)(b₂+1)(b₃+1) = 6`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open VertexAlgebraTools GeneratingFunctions VertexSuperAlgebra

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The values of the factors `f_b` on the plane `ε₃ = 0`, at `(ε₁, ε₂) = (a, -a)`. -/
theorem paramHom_boxFactor_of_eps₃_eq_zero (a ψ : K) (b : Box) :
    paramHom a (-a) ψ (boxFactor b) =
      if b 0 = b 1 ∧ b 1 = b 2 then ψ
      else if b 1 = b 2 then (((b 0 : ℤ) - b 1 : ℤ) : K)
      else if b 0 = b 2 then (((b 1 : ℤ) - b 0 : ℤ) : K)
      else if b 0 = b 1 then -(a ^ 2 * ψ) + (((b 2 : ℤ) - b 0 : ℤ) : K)
      else (((b 0 : ℤ) - b 1 : ℤ) : K) * a := by
  unfold boxFactor
  split_ifs <;> simp only [map_add, map_mul, map_neg, map_sub, map_natCast, paramHom_e₁, paramHom_e₂, paramHom_ψ,
    eps₃, sigma₃, boxWeight, Int.cast_sub, Int.cast_natCast] <;> ring

/-- **The weights of the null vectors of the linear `W_{1+∞}`.** Let `ε₁ = a ≠ 0` and `ε₂ = -a`, so that `ε₃ = 0`, and
let `c = a²ψ`. There is no nonzero null vector of weight `n` if and only if `n < N + 1` whenever `c = N`, and
`n < (N + 1)²` whenever `c = -N`, for the integers `N ≥ 0`. -/
theorem rad_inf_wt_eq_bot_iff_of_eps₃_eq_zero {a ψ : K} (ha : a ≠ 0) (n : ℕ) :
    rad (vacCoeff K a (-a) ψ) ⊓ wt K a (-a) ψ n = ⊥ ↔
      ∀ N : ℕ, (a ^ 2 * ψ = N → n < N + 1) ∧ (a ^ 2 * ψ = -(N : K) → n < (N + 1) ^ 2) := by
  have : CharZero K := algebraRat.charZero K
  obtain ⟨c, S, hc, hS, hS', hD⟩ := exists_vacDet_eq n
  have hc' : paramHom a (-a) ψ (MvPolynomial.C c) ≠ 0 := by
    simpa [paramHom] using (map_ne_zero (algebraMap ℚ K)).mpr hc
  rw [rad_inf_wt_eq_bot_iff_vacDet, hD, map_mul, map_multiset_prod, Multiset.map_map, Ne, mul_eq_zero,
    or_iff_right hc', Multiset.prod_eq_zero_iff, Multiset.mem_map]
  have hval := paramHom_boxFactor_of_eps₃_eq_zero a ψ
  constructor
  · -- the boxes `0`, `(0,0,N)`, `(N,N,0)` give factors that vanish
    intro hno N
    have h0 : a ^ 2 * ψ = 0 → ¬ 1 ≤ n := fun hψ h1 => by
      have hψ0 : ψ = 0 := by simpa [ha] using hψ
      exact hno ⟨0, hS' 0 ⟨0, rfl⟩ (by simpa using h1), by rw [Function.comp_apply, hval]; simp [hψ0]⟩
    refine ⟨fun hN => ?_, fun hN => ?_⟩
    · by_contra hlt
      push Not at hlt
      rcases Nat.eq_zero_or_pos N with rfl | hN0
      · exact h0 (by simpa using hN) (by omega)
      · refine hno ⟨![0, 0, N], hS' _ ⟨0, rfl⟩ (by simpa using hlt), ?_⟩
        rw [Function.comp_apply, hval]
        simp [hN0.ne, hN]
    · by_contra hlt
      push Not at hlt
      rcases Nat.eq_zero_or_pos N with rfl | hN0
      · exact h0 (by simpa using hN) (by simpa using hlt)
      · refine hno ⟨![N, N, 0], hS' _ ⟨2, rfl⟩ (by simpa [sq] using hlt), ?_⟩
        rw [Function.comp_apply, hval]
        simp [hN0.ne', hN]
  · -- a vanishing factor gives one of these boxes
    rintro hall ⟨b, hb, hf⟩
    obtain ⟨⟨i, hi⟩, hvol⟩ := hS b hb
    rw [Function.comp_apply, hval] at hf
    split_ifs at hf with h1 h2 h3 h4
    · obtain ⟨e1, e2⟩ := h1
      have hb0 : ∀ j, b j = 0 := fun j => by fin_cases i <;> fin_cases j <;> simp_all
      have := (hall 0).1 (by simp [hf])
      rw [hb0 0, hb0 1, hb0 2] at hvol
      omega
    · have : (b 0 : ℤ) - b 1 = 0 := by exact_mod_cast hf
      omega
    · have : (b 1 : ℤ) - b 0 = 0 := by exact_mod_cast hf
      omega
    · -- `b = (0,0,N)` or `b = (N,N,0)`
      have hc2 : a ^ 2 * ψ = (((b 2 : ℤ) - b 0 : ℤ) : K) := by linear_combination -hf
      fin_cases i
      · have hb0 : b 0 = 0 := hi
        have := (hall (b 2)).1 (by rw [hc2, hb0]; push_cast; ring)
        rw [hb0, ← h4, hb0] at hvol
        simp at hvol
        omega
      · have hb0 : b 0 = 0 := by simpa [h4] using hi
        have := (hall (b 2)).1 (by rw [hc2, hb0]; push_cast; ring)
        rw [hb0, ← h4, hb0] at hvol
        simp at hvol
        omega
      · have hb2 : b 2 = 0 := hi
        have := (hall (b 0)).2 (by rw [hc2, hb2]; push_cast; ring)
        rw [← h4, hb2] at hvol
        nlinarith [hvol, this]
    · have : (b 0 : ℤ) - b 1 = 0 := by
        have h' := mul_eq_zero.mp hf
        exact_mod_cast h'.resolve_right ha
      omega

/-- **The linear `W_{1+∞}` has null vectors if and only if the central charge `a²ψ` is an integer.** -/
theorem exists_mem_rad_ne_zero_iff_of_eps₃_eq_zero {a ψ : K} (ha : a ≠ 0) :
    (∃ x ∈ rad (vacCoeff K a (-a) ψ), x ≠ 0) ↔ ∃ N : ℤ, a ^ 2 * ψ = N := by
  constructor
  · rintro ⟨x, hx, hx0⟩
    by_contra hno
    push Not at hno
    -- there are no nonzero null vectors of any weight
    exact hx0 (eq_zero_of_mem_rad_of_forall_wt hx fun n =>
      (rad_inf_wt_eq_bot_iff_of_eps₃_eq_zero ha n).mpr fun N =>
        ⟨fun h => absurd (by exact_mod_cast h) (hno N), fun h => absurd (by push_cast; exact h) (hno (-N))⟩)
  · rintro ⟨N, hN⟩
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg N
    · have hne : rad (vacCoeff K a (-a) ψ) ⊓ wt K a (-a) ψ ((k + 1 : ℕ) : ℤ) ≠ ⊥ := fun hbot =>
        lt_irrefl _ ((((rad_inf_wt_eq_bot_iff_of_eps₃_eq_zero ha _).mp hbot) k).1 (by exact_mod_cast hN))
      obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      exact ⟨x, hx.1, hx0⟩
    · have hne : rad (vacCoeff K a (-a) ψ) ⊓ wt K a (-a) ψ (((k + 1) ^ 2 : ℕ) : ℤ) ≠ ⊥ := fun hbot =>
        lt_irrefl _ ((((rad_inf_wt_eq_bot_iff_of_eps₃_eq_zero ha _).mp hbot) k).2 (by push_cast at hN; exact hN))
      obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      exact ⟨x, hx.1, hx0⟩

/-- **The classical limit.** At `ε₁ = ε₂ = 0` and `ψ ≠ 0` the algebra has nonzero null vectors of weight `n` if and only
if `n ≥ 6`. -/
theorem rad_inf_wt_eq_bot_iff_of_eps_eq_zero {ψ : K} (hψ : ψ ≠ 0) (n : ℕ) :
    rad (vacCoeff K 0 0 ψ) ⊓ wt K 0 0 ψ n = ⊥ ↔ n < 6 := by
  have : CharZero K := algebraRat.charZero K
  obtain ⟨c, S, hc, hS, hS', hD⟩ := exists_vacDet_eq n
  have hc' : paramHom 0 0 ψ (MvPolynomial.C c) ≠ 0 := by
    simpa [paramHom] using (map_ne_zero (algebraMap ℚ K)).mpr hc
  rw [rad_inf_wt_eq_bot_iff_vacDet, hD, map_mul, map_multiset_prod, Multiset.map_map, Ne, mul_eq_zero,
    or_iff_right hc', Multiset.prod_eq_zero_iff, Multiset.mem_map]
  -- at `ε = 0` the factor `f_b` vanishes only for boxes with three different coordinates
  have hval : ∀ b : Box, paramHom 0 0 ψ (boxFactor b) =
      if b 0 = b 1 ∧ b 1 = b 2 then ψ
      else if b 1 = b 2 then (((b 0 : ℤ) - b 1 : ℤ) : K)
      else if b 0 = b 2 then (((b 1 : ℤ) - b 0 : ℤ) : K)
      else if b 0 = b 1 then (((b 2 : ℤ) - b 0 : ℤ) : K)
      else 0 := fun b => by
    unfold boxFactor
    split_ifs <;> simp only [map_add, map_mul, map_neg, map_sub, map_natCast, paramHom_e₁, paramHom_e₂,
      paramHom_ψ, eps₃, sigma₃, boxWeight, Int.cast_sub, Int.cast_natCast] <;> ring
  constructor
  · intro hno
    by_contra h6
    push Not at h6
    exact hno ⟨![0, 1, 2], hS' _ ⟨0, rfl⟩ (by simp; omega), by rw [Function.comp_apply, hval]; simp⟩
  · rintro h6 ⟨b, hb, hf⟩
    obtain ⟨⟨i, hi⟩, hvol⟩ := hS b hb
    rw [Function.comp_apply, hval] at hf
    split_ifs at hf with h1 h2 h3 h4
    · exact hψ hf
    · have : (b 0 : ℤ) - b 1 = 0 := by exact_mod_cast hf
      omega
    · have : (b 1 : ℤ) - b 0 = 0 := by exact_mod_cast hf
      omega
    · have : (b 2 : ℤ) - b 0 = 0 := by exact_mod_cast hf
      omega
    · -- three different coordinates, one of them zero: the cuboid has at least six boxes
      have h12 : b 1 ≠ b 2 := h2
      have h02 : b 0 ≠ b 2 := h3
      have h01 : b 0 ≠ b 1 := h4
      fin_cases i
      · change b 0 = 0 at hi
        rw [hi] at hvol h01 h02
        simp only [zero_add, one_mul] at hvol
        rcases lt_or_gt_of_ne h12 with h | h
        · exact absurd ((Nat.mul_le_mul (show 2 ≤ b 1 + 1 by omega) (show 3 ≤ b 2 + 1 by omega)).trans hvol)
            (by omega)
        · exact absurd ((Nat.mul_le_mul (show 3 ≤ b 1 + 1 by omega) (show 2 ≤ b 2 + 1 by omega)).trans hvol)
            (by omega)
      · change b 1 = 0 at hi
        rw [hi] at hvol h01 h12
        simp only [zero_add, mul_one] at hvol
        rcases lt_or_gt_of_ne h02 with h | h
        · exact absurd ((Nat.mul_le_mul (show 2 ≤ b 0 + 1 by omega) (show 3 ≤ b 2 + 1 by omega)).trans hvol)
            (by omega)
        · exact absurd ((Nat.mul_le_mul (show 3 ≤ b 0 + 1 by omega) (show 2 ≤ b 2 + 1 by omega)).trans hvol)
            (by omega)
      · change b 2 = 0 at hi
        rw [hi] at hvol h02 h12
        simp only [zero_add, mul_one] at hvol
        rcases lt_or_gt_of_ne h01 with h | h
        · exact absurd ((Nat.mul_le_mul (show 2 ≤ b 0 + 1 by omega) (show 3 ≤ b 1 + 1 by omega)).trans hvol)
            (by omega)
        · exact absurd ((Nat.mul_le_mul (show 3 ≤ b 0 + 1 by omega) (show 2 ≤ b 1 + 1 by omega)).trans hvol)
            (by omega)

end W1Infinity.W1Inf
