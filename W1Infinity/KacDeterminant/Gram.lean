module

public import W1Infinity.KacDeterminant.Invariance
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The vacuum Kac determinant

For a weight `d` the Gram matrix `gram R ε₁ ε₂ ψ d` has the entries `⟨0|(basis m)₍₂d₋₁₎(basis m')⟩`, for the monomials
`m`, `m'` of weight `d` (the rows of the matrix `pairing` of `W1Infinity.NullVectors` with `n = 2d - 1`). Its
determinant over `ℚ[ε₁, ε₂, ψ]` is the vacuum Kac determinant `vacDet d`.

* `mem_rad_iff_forall_wt`: **exactness.** A vector `x` of weight `d` is a null vector if and only if `⟨0|y₍₂d₋₁₎x⟩ = 0`
  for all `y` of weight `d`. This holds over every commutative `ℚ`-algebra and for all parameters.
* `mem_rad_iff_mulVec`: in coordinates, the null vectors of weight `d` are the kernel of the Gram matrix.
* `rad_inf_wt_eq_bot_iff_vacDet`: over a field, `W_{1+∞}` has a nonzero null vector of weight `d` if and only if the
  value of `vacDet d` at the parameters is zero.
* `eq_zero_of_mem_rad_of_forall_wt`: a null vector is zero if no weight has nonzero null vectors.
* `gram_transpose`: the Gram matrix is symmetric. `map_gram`, `paramHom_vacDet`: it commutes with the specialization of
  the parameters.
* `vacDet_ne_zero`: `vacDet d ≠ 0`, because at `(ε₁, ε₂, ψ) = (1, -1, d)` there are no null vectors of weight `d`
  (`eq_zero_of_mem_rad_special`).

*Proof of the exactness.* For `b` of weight `e` the number `⟨0|b₍ₙ₎x⟩` can be different from zero only for
`n = e + d - 1`. Let `x` satisfy the condition. For `e ≤ d` the vector `T^{d-e}b` has weight `d`, so
`⟨0|b₍ₑ₊d₋₁₎x⟩ = 0` (`vacCoeff_prod_eq_zero_of_le`). For `e > d` the invariance under `L₁` (`vacCoeff_invariance`)
gives `(e - d) ⟨0|b₍ₑ₊d₋₁₎x⟩ = -⟨0|b₍ₑ₊d₋₂₎L₁x⟩ - ⟨0|(L₁b)₍ₑ₊d₋₂₎x⟩`. The second term is zero by induction on `e`. The
vector `L₁x` has weight `d - 1` and satisfies the condition again, by the invariance for the weights `d - 1` and `d`.
So the first term is zero by induction on `d`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open W1Infinity.VOA VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ : R}

/-! ### Exactness -/

/-- The vector `L₁x` has weight `d - 1`. -/
theorem stress_two_mem_wt {d : ℤ} {x : W1Inf R ε₁ ε₂ ψ} (hx : x ∈ wt R ε₁ ε₂ ψ d) :
    prod (𝕜 := R) 2 (stress ε₁ ε₂ ψ) x ∈ wt R ε₁ ε₂ ψ (d - 1) := by
  have h := prod_mem_wt (stress_mem_wt ε₁ ε₂ ψ) hx 2
  rwa [show (2 : ℤ) + d - 2 - 1 = d - 1 by ring] at h

/-- The induction on `e` in the exactness: let `⟨0|y₍₂d₋₁₎x⟩ = 0` for all `y` of weight `d`, and let
`⟨0|b₍ₑ₊d₋₂₎L₁x⟩ = 0` for all `b` of every weight `e`. Then `⟨0|b₍ₑ₊d₋₁₎x⟩ = 0` for all `b` of every weight `e`. -/
theorem vacCoeff_prod_eq_zero_of_stress_two {d : ℕ} {x : W1Inf R ε₁ ε₂ ψ}
    (h : ∀ y ∈ wt R ε₁ ε₂ ψ d, vacCoeff R ε₁ ε₂ ψ (prod (𝕜 := R) (2 * (d : ℤ) - 1) y x) = 0)
    (hL : ∀ (e : ℕ) (b : W1Inf R ε₁ ε₂ ψ), b ∈ wt R ε₁ ε₂ ψ e →
      vacCoeff R ε₁ ε₂ ψ (prod (𝕜 := R) ((e : ℤ) + d - 2) b (prod (𝕜 := R) 2 (stress ε₁ ε₂ ψ) x)) = 0)
    (e : ℕ) {b : W1Inf R ε₁ ε₂ ψ} (hb : b ∈ wt R ε₁ ε₂ ψ e) :
    vacCoeff R ε₁ ε₂ ψ (prod (𝕜 := R) ((e : ℤ) + d - 1) b x) = 0 := by
  induction e generalizing b with
  | zero => exact vacCoeff_prod_eq_zero_of_le (Nat.zero_le d) hb h
  | succ e ihe =>
    rcases le_or_gt (e + 1) d with hed | hed
    · exact vacCoeff_prod_eq_zero_of_le hed hb h
    -- for `e + 1 > d`, the invariance under `L₁` with the weights `e + 1` and `d`
    have hinv := vacCoeff_invariance d hb x
    have hb' : prod (𝕜 := R) 2 (stress ε₁ ε₂ ψ) b ∈ wt R ε₁ ε₂ ψ (e : ℤ) := by
      have h' := stress_two_mem_wt hb
      rwa [Nat.cast_succ, add_sub_cancel_right] at h'
    have h3 := ihe hb'
    rw [show (e : ℤ) + d - 1 = ((e + 1 : ℕ) : ℤ) + d - 2 by push_cast; ring] at h3
    rw [hL (e + 1) b hb, h3, zero_add, add_zero] at hinv
    -- the factor `e + 1 - d` is a positive integer
    have hu : IsUnit (((e + 1 : ℕ) : R) - d) := by
      rw [show ((e + 1 : ℕ) : R) - d = ((e + 1 - d : ℕ) : R) by rw [Nat.cast_sub hed.le]]
      exact isUnit_natCast_of_pos (by omega)
    exact hu.mul_right_eq_zero.mp hinv

/-- The core of the exactness, by induction on `d`: if `⟨0|y₍₂d₋₁₎x⟩ = 0` for all `y` of weight `d`, then
`⟨0|b₍ₑ₊d₋₁₎x⟩ = 0` for all `b` of every weight `e`. The vector `L₁x` has weight `d - 1` and satisfies the condition
for `d - 1`. -/
theorem vacCoeff_prod_eq_zero_of_forall_wt (d : ℕ) {x : W1Inf R ε₁ ε₂ ψ} (hx : x ∈ wt R ε₁ ε₂ ψ d)
    (h : ∀ y ∈ wt R ε₁ ε₂ ψ d, vacCoeff R ε₁ ε₂ ψ (prod (𝕜 := R) (2 * (d : ℤ) - 1) y x) = 0) (e : ℕ)
    {b : W1Inf R ε₁ ε₂ ψ} (hb : b ∈ wt R ε₁ ε₂ ψ e) :
    vacCoeff R ε₁ ε₂ ψ (prod (𝕜 := R) ((e : ℤ) + d - 1) b x) = 0 := by
  induction d generalizing x e b with
  | zero =>
    refine vacCoeff_prod_eq_zero_of_stress_two h (fun e' b' _ => ?_) e hb
    -- `L₁x` has weight `-1`
    rw [eq_zero_of_wt_neg (by norm_num) (stress_two_mem_wt hx), map_zero, map_zero]
  | succ d ih =>
    refine vacCoeff_prod_eq_zero_of_stress_two h (fun e' b' hb' => ?_) e hb
    have hLx : prod (𝕜 := R) 2 (stress ε₁ ε₂ ψ) x ∈ wt R ε₁ ε₂ ψ (d : ℤ) := by
      have h' := stress_two_mem_wt hx
      rwa [Nat.cast_succ, add_sub_cancel_right] at h'
    -- `L₁x` satisfies the condition for `d`, by the invariance with the weights `d` and `d + 1`
    have hLh : ∀ y ∈ wt R ε₁ ε₂ ψ d, vacCoeff R ε₁ ε₂ ψ
        (prod (𝕜 := R) (2 * (d : ℤ) - 1) y (prod (𝕜 := R) 2 (stress ε₁ ε₂ ψ) x)) = 0 := by
      intro y hy
      have hinv := vacCoeff_invariance (d + 1) hy x
      have h2 := vacCoeff_prod_eq_zero_of_le (Nat.le_succ d) hy h
      have h3 : vacCoeff R ε₁ ε₂ ψ (prod (𝕜 := R) ((d : ℤ) + ((d + 1 : ℕ) : ℤ) - 2)
          (prod (𝕜 := R) 2 (stress ε₁ ε₂ ψ) y) x) = 0 := by
        rcases Nat.eq_zero_or_pos d with rfl | hd
        · rw [eq_zero_of_wt_neg (by norm_num) (stress_two_mem_wt hy), map_zero, LinearMap.zero_apply,
            map_zero]
        · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
          have hy' : prod (𝕜 := R) 2 (stress ε₁ ε₂ ψ) y ∈ wt R ε₁ ε₂ ψ (d' : ℤ) := by
            have h' := stress_two_mem_wt hy
            rwa [Nat.cast_succ, add_sub_cancel_right] at h'
          have h4 := vacCoeff_prod_eq_zero_of_le (show d' ≤ d' + 1 + 1 by omega) hy' h
          rwa [show (d' : ℤ) + ((d' + 1 + 1 : ℕ) : ℤ) - 1 = ((d' + 1 : ℕ) : ℤ) + ((d' + 1 + 1 : ℕ) : ℤ) - 2 by
            push_cast; ring] at h4
      rw [h2, h3, mul_zero, add_zero, add_zero] at hinv
      rwa [show (d : ℤ) + ((d + 1 : ℕ) : ℤ) - 2 = 2 * (d : ℤ) - 1 by push_cast; ring] at hinv
    have h5 := ih hLx hLh e' hb'
    rwa [show (e' : ℤ) + d - 1 = (e' : ℤ) + ((d + 1 : ℕ) : ℤ) - 2 by push_cast; ring] at h5

/-- **The null vectors of weight `d` are determined by the pairing with weight `d`.** A vector `x` of weight `d` is a
null vector if and only if `⟨0|y₍₂d₋₁₎x⟩ = 0` for all `y` of weight `d`. -/
theorem mem_rad_iff_forall_wt {d : ℕ} {x : W1Inf R ε₁ ε₂ ψ} (hx : x ∈ wt R ε₁ ε₂ ψ d) :
    x ∈ rad (vacCoeff R ε₁ ε₂ ψ) ↔
      ∀ y ∈ wt R ε₁ ε₂ ψ d, vacCoeff R ε₁ ε₂ ψ (prod (𝕜 := R) (2 * (d : ℤ) - 1) y x) = 0 := by
  refine ⟨fun hr y _ => hr y _, fun h b n => ?_⟩
  induction b using homogeneous_induction with
  | h0 => rw [map_zero, LinearMap.zero_apply, map_zero]
  | hadd b c hb hc => rw [map_add, LinearMap.add_apply, map_add, hb, hc, add_zero]
  | hhom e b hb =>
    -- only the mode `n = e + d - 1` gives a vacuum component
    by_cases hn : n = (e : ℤ) + d - 1
    · subst hn
      exact vacCoeff_prod_eq_zero_of_forall_wt d hx h e hb
    · exact vacCoeff_of_wt (d := (e : ℤ) + d - n - 1) (by omega) (prod_mem_wt hb hx n)

/-! ### The Gram matrix -/

variable (R ε₁ ε₂ ψ) in
/-- **The Gram matrix of weight `d`**: the entry of the monomials `m`, `m'` of weight `d` is
`⟨0|(basis m)₍₂d₋₁₎(basis m')⟩`. -/
def gram (d : ℕ) : Matrix (WtIndex d) (WtIndex d) R :=
  Matrix.of fun m m' => pairing R ε₁ ε₂ ψ (m.1, 2 * (d : ℤ) - 1) m'.1

/-- The entries of the Gram matrix. -/
theorem gram_apply (d : ℕ) (m m' : WtIndex d) :
    gram R ε₁ ε₂ ψ d m m' =
      vacCoeff R ε₁ ε₂ ψ (prod (𝕜 := R) (2 * (d : ℤ) - 1) (basis m.1) (basis m'.1)) := rfl

/-- The Gram matrix commutes with the specialization of the parameters. -/
theorem map_gram (d : ℕ) :
    (gram Par Par.e₁ Par.e₂ Par.ψ d).map (paramHom ε₁ ε₂ ψ) = gram R ε₁ ε₂ ψ d := by
  ext m m'
  exact paramHom_pairing _ _

/-- **The Gram matrix is symmetric**, by skew symmetry: `⟨0|a₍ₙ₎b⟩ = (-1)^(n+1) ⟨0|b₍ₙ₎a⟩`, and `n + 1 = 2d` is even. -/
theorem gram_transpose (d : ℕ) : (gram R ε₁ ε₂ ψ d).transpose = gram R ε₁ ε₂ ψ d := by
  ext m m'
  rw [Matrix.transpose_apply, gram_apply, gram_apply, apply_prod_skew vacCoeff_T,
    show 2 * (d : ℤ) - 1 + 1 = d + d by ring, intSign_add, intSign_mul_self, one_mul]

/-- **The vacuum Kac determinant** of weight `d`: the determinant of the Gram matrix over `ℚ[ε₁, ε₂, ψ]`. -/
def vacDet (d : ℕ) : Par := (gram Par Par.e₁ Par.e₂ Par.ψ d).det

/-- The value of the vacuum Kac determinant at the parameters is the determinant of the Gram matrix. -/
theorem paramHom_vacDet (d : ℕ) : paramHom ε₁ ε₂ ψ (vacDet d) = (gram R ε₁ ε₂ ψ d).det := by
  rw [vacDet, RingHom.map_det, RingHom.mapMatrix_apply, map_gram]

/-- The coordinates of a combination of the monomials of weight `d`. -/
theorem coeff_sum_wtIndex {d : ℕ} (c : WtIndex d → R) (j : WtIndex d) :
    (∑ k : WtIndex d, c k • (basis k.1 : W1Inf R ε₁ ε₂ ψ)).coeff j.1 = c j := by
  classical
  change coeffLinear (∑ k : WtIndex d, c k • (basis k.1 : W1Inf R ε₁ ε₂ ψ)) j.1 = c j
  rw [map_sum, Finset.sum_apply', Finset.sum_eq_single j]
  · rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    change c j * (basis j.1 : W1Inf R ε₁ ε₂ ψ).coeff j.1 = c j
    rw [coeff_basis, Finsupp.single_eq_same, mul_one]
  · intro k _ hk
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    change c k * (basis k.1 : W1Inf R ε₁ ε₂ ψ).coeff j.1 = 0
    rw [coeff_basis, Finsupp.single_eq_of_ne (fun e => hk (Subtype.ext e).symm), mul_zero]
  · exact fun h0 => absurd (Finset.mem_univ j) h0

/-- **The null vectors of weight `d` in coordinates**: a vector of weight `d` is a null vector if and only if its
coordinates are in the kernel of the Gram matrix. -/
theorem mem_rad_iff_mulVec {d : ℕ} {x : W1Inf R ε₁ ε₂ ψ} (hx : x ∈ wt R ε₁ ε₂ ψ d) :
    x ∈ rad (vacCoeff R ε₁ ε₂ ψ) ↔ (gram R ε₁ ε₂ ψ d).mulVec (fun m => x.coeff m.1) = 0 := by
  -- the pairing of `y` with `x` in the coordinates of `x`
  have key : ∀ y : W1Inf R ε₁ ε₂ ψ, vacCoeff R ε₁ ε₂ ψ (prod (𝕜 := R) (2 * (d : ℤ) - 1) y x) =
      ∑ j : WtIndex d, vacCoeff R ε₁ ε₂ ψ (prod (𝕜 := R) (2 * (d : ℤ) - 1) y (basis j.1)) * x.coeff j.1 := by
    intro y
    conv_lhs => rw [eq_sum_wtIndex hx]
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, map_smul, smul_eq_mul, mul_comm]
  rw [mem_rad_iff_forall_wt hx]
  refine ⟨fun h => funext fun m => ?_, fun h y hy => ?_⟩
  · have hm : (basis m.1 : W1Inf R ε₁ ε₂ ψ) ∈ wt R ε₁ ε₂ ψ d := by
      have h' := basis_mem_wt (R := R) (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) m.1
      rwa [m.2] at h'
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    exact (key (basis m.1)).symm.trans (h _ hm)
  · rw [eq_sum_wtIndex hy, map_sum, LinearMap.sum_apply, map_sum]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, key]
    have h1 := congrFun h m
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h1
    rw [show ∑ j : WtIndex d, vacCoeff R ε₁ ε₂ ψ (prod (𝕜 := R) (2 * (d : ℤ) - 1) (basis m.1) (basis j.1)) *
      x.coeff j.1 = 0 from h1, mul_zero]

/-- There are no null vectors of weight `d` at parameters where the vacuum Kac determinant is not a zero divisor. -/
theorem eq_zero_of_mem_rad_of_vacDet {d : ℕ} (hd : ∀ r : R, paramHom ε₁ ε₂ ψ (vacDet d) * r = 0 → r = 0)
    {x : W1Inf R ε₁ ε₂ ψ} (hx : x ∈ wt R ε₁ ε₂ ψ d) (h : x ∈ rad (vacCoeff R ε₁ ε₂ ψ)) : x = 0 := by
  classical
  have h1 := (mem_rad_iff_mulVec hx).mp h
  -- multiply by the adjugate
  have h2 : (gram R ε₁ ε₂ ψ d).det • (fun j : WtIndex d => x.coeff j.1) = 0 := by
    have h3 : (gram R ε₁ ε₂ ψ d).adjugate.mulVec ((gram R ε₁ ε₂ ψ d).mulVec fun j => x.coeff j.1) =
        (gram R ε₁ ε₂ ψ d).det • fun j => x.coeff j.1 := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [← h3, h1, Matrix.mulVec_zero]
  rw [eq_sum_wtIndex hx]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h4 : x.coeff j.1 = 0 := hd _ (by
    rw [paramHom_vacDet]
    exact congrFun h2 j)
  rw [h4, zero_smul]

/-- **A null vector is zero if no weight has nonzero null vectors**, because its homogeneous components are null
vectors (`wtProj_mem_rad`). -/
theorem eq_zero_of_mem_rad_of_forall_wt {x : W1Inf R ε₁ ε₂ ψ} (hx : x ∈ rad (vacCoeff R ε₁ ε₂ ψ))
    (h : ∀ n : ℕ, rad (vacCoeff R ε₁ ε₂ ψ) ⊓ wt R ε₁ ε₂ ψ n = ⊥) : x = 0 := by
  obtain ⟨S, -, hS⟩ := wt_decomp x
  rw [hS]
  refine Finset.sum_eq_zero fun e _ => ?_
  rcases lt_or_ge e 0 with he | he
  · exact eq_zero_of_wt_neg he (wtProj_mem e x)
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le he
    have hm : wtProj (n : ℤ) x ∈ rad (vacCoeff R ε₁ ε₂ ψ) ⊓ wt R ε₁ ε₂ ψ n := ⟨wtProj_mem_rad hx _, wtProj_mem _ x⟩
    rw [h n] at hm
    exact (Submodule.mem_bot R).mp hm

/-! ### Fields -/

section Field

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ : K}

/-- **The vacuum Kac determinant detects the null vectors.** Over a field, `W_{1+∞}` has no null vectors of weight `d`
other than zero if and only if the value of `vacDet d` at the parameters is not zero. -/
theorem rad_inf_wt_eq_bot_iff_vacDet (d : ℕ) :
    rad (vacCoeff K ε₁ ε₂ ψ) ⊓ wt K ε₁ ε₂ ψ d = ⊥ ↔ paramHom ε₁ ε₂ ψ (vacDet d) ≠ 0 := by
  classical
  rw [paramHom_vacDet, Ne, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro h ⟨v, hv, hMv⟩
    -- the vector of weight `d` with the coordinates `v`
    set x : W1Inf K ε₁ ε₂ ψ := ∑ j : WtIndex d, v j • basis j.1 with hxdef
    have hxw : x ∈ wt K ε₁ ε₂ ψ d := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (by
      have h' := basis_mem_wt (R := K) (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) j.1
      rwa [j.2] at h')
    have hcoeff : ∀ m : WtIndex d, x.coeff m.1 = v m := fun m => by
      rw [hxdef]
      exact coeff_sum_wtIndex v m
    have hxr : x ∈ rad (vacCoeff K ε₁ ε₂ ψ) :=
      (mem_rad_iff_mulVec hxw).mpr (by rw [show (fun m : WtIndex d => x.coeff m.1) = v from funext hcoeff]; exact hMv)
    have hx0 : x = 0 := by
      have h' : x ∈ rad (vacCoeff K ε₁ ε₂ ψ) ⊓ wt K ε₁ ε₂ ψ d := ⟨hxr, hxw⟩
      rwa [h, Submodule.mem_bot] at h'
    exact hv (funext fun m => by rw [← hcoeff m, hx0]; rfl)
  · intro h
    refine eq_bot_iff.mpr fun x hx => (Submodule.mem_bot K).mpr ?_
    by_contra hx0
    refine h ⟨fun j => x.coeff j.1, fun hv => hx0 ?_, (mem_rad_iff_mulVec hx.2).mp hx.1⟩
    rw [eq_sum_wtIndex hx.2]
    exact Finset.sum_eq_zero fun j _ => by rw [show x.coeff j.1 = 0 from congrFun hv j, zero_smul]

end Field

/-- At `(ε₁, ε₂, ψ) = (1, -1, d)` the vacuum Kac determinant of weight `d` is not zero. -/
theorem paramHom_special_vacDet_ne_zero (d : ℕ) :
    paramHom ((1 : ℚˣ) : ℚ) ((-1 : ℚˣ) : ℚ) (d * level₃ 1 (-1)) (vacDet d) ≠ 0 := by
  refine (rad_inf_wt_eq_bot_iff_vacDet d).mp (eq_bot_iff.mpr fun x hx => (Submodule.mem_bot ℚ).mpr ?_)
  exact eq_zero_of_mem_rad_special d (fun m hm => by have := mem_wt.mp hx.2 m hm; omega) hx.1

/-- **The vacuum Kac determinant is not zero.** -/
theorem vacDet_ne_zero (d : ℕ) : vacDet d ≠ 0 := fun h =>
  paramHom_special_vacDet_ne_zero d (by rw [h, map_zero])

end W1Infinity.W1Inf
