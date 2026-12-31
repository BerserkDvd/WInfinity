module

public import W1Infinity.KacDeterminant.GffPositivity
public import W1Infinity.KacDeterminant.Gram
public import W1Infinity.KacDeterminant.GramModes
public import W1Infinity.KacDeterminant.TopCoeff

/-!
# The top coefficient of the vacuum Kac determinant

Over `K[X]`, `K` a domain containing `ℚ`, take the parameters `ε₁ = a`, `ε₂ = b` with `ab ≠ 0` and `ψ = X`. For a
monomial `m` with the letters `∂^r u_s` let `δ_m = ∑ (2s - 1)` (`wMonDelta`) and `f_m = ∑ (s - 1)` (`wMonSigmaExp`).

* `coeff_det_top`: a determinant whose entries have degrees at most `(w_i + w_j)/2` has degree at most `∑ wᵢ`, and its
  coefficient there is the determinant of the top coefficients.
* `gram_mul_eq_sum`: the entry of `m`, `m'` of the Gram matrix, times `(ab)ⁿ`, through the Wick powers `nilPow`
  (`vacCoeff_prod_derivWord_mul` for the two words).
* `gram_coeff_eq_zero`, `gram_coeff_top`: **the entries of the Gram matrix.** The entry of `m`, `m'` has degree at
  most `(δ_m + δ_{m'})/2` in `ψ`, and its coefficient there is `(-1)^{d-|m|} ρ_m ρ_{m'} σ₃^{f_m + f_{m'}}` times the
  entry of the Gram matrix of generalized free fields `gffMatrix d` (`gffTop`), `ρ_m = ∏ 1/(s - 1)!`.
* `gramPT_top`, `gram_sum_bij`: for each bijection `τ` between the letters of `m'` and of `m`, only one choice of the
  annihilation modes contributes, `j = w + w' - 1` at each pair, and the pair factor is the kernel of the generalized
  free fields with signs and factorials (`gramPairQ`).
* `gram_det_top`: **the leading coefficient of the vacuum Kac determinant**.
  The vacuum Kac determinant has degree at most `kacTop d = ∑_m δ_m` in `ψ`, and
  its coefficient there is `c_d σ₃^{e_d}`, `e_d = 2 ∑_m f_m` (`kacExp`), with the rational number
  `c_d = kacConst d ≠ 0`.

*Proof.* By the mode expansion (`vacCoeff_prod_derivWord`) and the bridge (`vacCoeff_modes_gen`) every entry is a sum
of `C(λ, k)` times coefficients of `nilPow k s`, where `s` lists the spins of the letters of `m'` and of `m`, so
`μ(s) = δ_m + δ_{m'}` (`topWeight_gramSpin`). By the degree bound (`Ser.nilPow_eq_zero_of_lt`) only `k ≤ μ(s)/2`
occurs, and `C(λ, k)` has degree `k`. At `k = μ(s)/2` the coefficients are sums over the bijections between the letters
of `m` and of `m'` (`Ser.coeff_nilPow_top`); in each of them the annihilation modes are fixed, and the product over the
pairs is the kernel of the generalized free fields, up to the factors above:
`r'! (-1)^r r! C(w + w' - 1, r) · pairTop = (-1)^{s+r-1} k(ℓ, ℓ')/((s-1)! (t-1)!) · (-ab)(-ε₃)^{s+t-2}` for the letters
`ℓ = ∂^r u_s` of `m` and `ℓ' = ∂^{r'} u_t` of `m'`. With `C(λ, t) = (-ab)^t ψ^t/t! + ⋯` the powers of `ab` and `ε₃`
collect to `(ab)ⁿ σ₃^{f_m + f_{m'}}`. A determinant whose entries have degrees at most `(wᵢ + wⱼ)/2` is handled by the
substitution `ψ ↦ ψ²` (`coeff_det_top`). The matrix of the top coefficients is `diag(σ₃^f) · gffTop · diag(σ₃^f)`, and
its determinant is `c_d σ₃^{e_d}`; `c_d ≠ 0` because `gffMatrix d` is positive definite (`det_gffMatrix_ne_zero`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open VertexAlgebraTools W1Infinity.Fock VertexSuperAlgebra
open Polynomial

/-! ### Determinants with bounded degrees -/

/-- The coefficient of a product at the sum of bounds of the degrees of the factors. -/
private theorem coeff_prod_sum_of_natDegree_le {ι K : Type*} [CommRing K] (s : Finset ι) (f : ι → K[X])
    (n : ι → ℕ) (h : ∀ i ∈ s, (f i).natDegree ≤ n i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, n i) = ∏ i ∈ s, (f i).coeff (n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha,
      coeff_mul_add_eq_of_natDegree_le (h a (Finset.mem_insert_self a s)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]
    exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- **The top coefficient of a determinant.** If the entry `(i, j)` of a matrix of polynomials has degree at most
`(wᵢ + wⱼ)/2`, then the determinant has degree at most `∑ wᵢ`, and its coefficient of degree `∑ wᵢ` is the
determinant of the coefficients of degree `(wᵢ + wⱼ)/2` (zero where `wᵢ + wⱼ` is odd). -/
theorem coeff_det_top {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K] (G : Matrix ι ι K[X]) (w : ι → ℕ)
    (h : ∀ i j t, w i + w j < 2 * t → (G i j).coeff t = 0) :
    (∀ t, ∑ i, w i < t → G.det.coeff t = 0) ∧
      G.det.coeff (∑ i, w i) =
        (Matrix.of fun i j => if Even (w i + w j) then (G i j).coeff ((w i + w j) / 2) else 0).det := by
  -- substitute `ψ ↦ ψ²`: then the entry `(i, j)` has degree at most `wᵢ + wⱼ`
  set H : Matrix ι ι K[X] := (Polynomial.expand K 2 : K[X] →+* K[X]).mapMatrix G with hH
  have hdet : ∀ t, (Polynomial.expand K 2 G.det).coeff (2 * t) = G.det.coeff t := fun t => by
    rw [Polynomial.coeff_expand two_pos, ite_eq_left (dvd_mul_right 2 t), Nat.mul_div_cancel_left t two_pos]
  have hdetH : H.det = Polynomial.expand K 2 G.det := by
    rw [hH, ← RingHom.map_det]; rfl
  have hHdeg : ∀ i j, (H i j).natDegree ≤ w i + w j := fun i j => by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun t ht => ?_
    change (Polynomial.expand K 2 (G i j)).coeff t = 0
    rw [Polynomial.coeff_expand two_pos]
    split_ifs with h2
    · obtain ⟨u, rfl⟩ := h2
      rw [Nat.mul_div_cancel_left u two_pos]
      exact h i j u (by exact_mod_cast ht)
    · rfl
  -- the degree of each term of the Leibniz formula
  have hterm : ∀ σ : Equiv.Perm ι, (∏ i, H (σ i) i).natDegree ≤ 2 * ∑ i, w i := fun σ => by
    refine (natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun i _ => hHdeg (σ i) i).trans_eq ?_)
    rw [Finset.sum_add_distrib, Equiv.sum_comp σ w, two_mul]
  have hsmul : ∀ (z : ℤˣ) (p : K[X]) (n : ℕ), (z • p).coeff n = (z : ℤ) • p.coeff n := fun _ _ _ => rfl
  constructor
  · intro t ht
    rw [← hdet, ← hdetH, Matrix.det_apply, finsetSum_coeff]
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [hsmul, coeff_eq_zero_of_natDegree_lt ((hterm σ).trans_lt (by omega)), smul_zero]
  · rw [← hdet, ← hdetH, Matrix.det_apply, Matrix.det_apply, finsetSum_coeff]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hsmul, Units.smul_def]
    congr 1
    have h2 : 2 * ∑ i, w i = ∑ i, (w (σ i) + w i) := by
      rw [Finset.sum_add_distrib, Equiv.sum_comp σ w, two_mul]
    rw [h2, coeff_prod_sum_of_natDegree_le _ _ _ fun i _ => hHdeg (σ i) i]
    refine Finset.prod_congr rfl fun i _ => ?_
    change (Polynomial.expand K 2 (G (σ i) i)).coeff _ = _
    rw [Polynomial.coeff_expand two_pos, Matrix.of_apply]
    simp only [even_iff_two_dvd]

/-! ### The entries of the Gram matrix -/

/-- `δ_m = ∑ (2s - 1)` over the letters `∂^r u_s` of `m`. The entry `(m, m')` has degree `≤ (δ_m + δ_{m'})/2` in `ψ`. -/
def wMonDelta (m : WMonomial) : ℕ := ((wMonList m).map fun l => 2 * l.1 + 1).sum

/-- `f_m = ∑ (s - 1)` over the letters `∂^r u_s` of `m`: the exponent of `σ₃` of the row of `m`. -/
def wMonSigmaExp (m : WMonomial) : ℕ := ((wMonList m).map Prod.fst).sum

/-- `ρ_m = ∏ 1/(s - 1)!` over the letters `∂^r u_s` of `m`. -/
def wMonFactInv (m : WMonomial) : ℚ := ((wMonList m).map fun l => ((l.1.factorial : ℚ))⁻¹).prod

/-- The top coefficients of the Gram matrix, without the power of `σ₃`:
`(-1)^{d-|m|} ρ_m ρ_{m'}` times the Gram matrix of generalized free fields. -/
def gffTop (d : ℕ) (m m' : WtIndex d) : ℚ :=
  (-1) ^ (d - (wMonList m.1).length) * wMonFactInv m.1 * wMonFactInv m'.1 * gffMatrix d m m'

/-- `δ_m = 2 f_m + |m|`. -/
theorem wMonDelta_eq (m : WMonomial) : wMonDelta m = 2 * wMonSigmaExp m + (wMonList m).length := by
  unfold wMonDelta wMonSigmaExp
  induction wMonList m with
  | nil => rfl
  | cons l L ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring

/-- The Gram matrix of generalized free fields vanishes between monomials with different numbers of letters. -/
private theorem gffMatrix_eq_zero_of_length_ne {d : ℕ} {m m' : WtIndex d}
    (h : (wMonList m.1).length ≠ (wMonList m'.1).length) : gffMatrix d m m' = 0 := by
  have : IsEmpty (Fin (wMonList m'.1).length ≃ Fin (wMonList m.1).length) :=
    ⟨fun σ => h (by simpa using (Fintype.card_congr σ).symm)⟩
  simp [gffMatrix]

/-- The weight `μ` of the spins of the pairing of two words: `δ` of the letters of `l'` plus `δ` of those of `l`. -/
theorem topWeight_gramSpin (l l' : List (ℕ × ℕ)) :
    topWeight (fun i => gramSpin l l' i + 1) =
      (l'.map fun x => 2 * x.1 + 1).sum + (l.map fun x => 2 * x.1 + 1).sum := by
  have h : ∀ i, 2 * (gramSpin l l' i + 1) - min (gramSpin l l' i + 1) 1 = 2 * gramSpin l l' i + 1 := fun i => by
    rw [min_eq_right (by omega)]; omega
  rw [topWeight, Finset.sum_congr rfl fun i _ => h i, Fin.sum_univ_add]
  simp only [gramSpin, Fin.append_left, Fin.append_right]
  rw [Fintype.sum_equiv Fin.revPerm (fun i => 2 * (l'.get i.rev).1 + 1) (fun i => 2 * (l'.get i).1 + 1)
    fun i => by rw [Fin.revPerm_apply]]
  simp only [List.get_eq_getElem]
  rw [Fin.sum_univ_fun_getElem l' (fun x : ℕ × ℕ => 2 * x.1 + 1),
    Fin.sum_univ_fun_getElem l (fun x : ℕ × ℕ => 2 * x.1 + 1)]

section Entries

variable {K : Type*} [CommRing K] [IsDomain K] [Algebra ℚ K] {a b : K}

omit [IsDomain K] in
/-- The entries of the Gram matrix through the Wick powers (`vacCoeff_prod_derivWord_mul` for the two words). -/
theorem gram_mul_eq_sum {d : ℕ} (m m' : WtIndex d) :
    gram K[X] (C a) (C b) X d m m' * C (a * b) ^ ((wMonList m'.1).length + (wMonList m.1).length) =
      ∑ j : Fin (wMonList m.1).length → Fin (2 * d + 1),
        if ∑ i, (((j i : ℕ) : ℤ) + 1) = 2 * (d : ℤ) - 1 + 1 then
          C (algebraMap ℚ K (gramPref (wMonList m.1) (wMonList m'.1) fun i => j i)) *
            ∑ k ∈ Finset.range (∑ i, (gramSpin (wMonList m.1) (wMonList m'.1) i + 1) + 1),
              genChoose (lamOf (C a) (C b) (X : K[X])) k *
                C (Ser.coeff (nilPow Ser.D Ser.invSq (Ser.const K _ (a * b)) (Ser.const K _ (eps₃ a b)) k
                  fun i => gramSpin (wMonList m.1) (wMonList m'.1) i + 1)
                  (gramExp (wMonList m.1) (wMonList m'.1) fun i => j i))
        else 0 := by
  rw [gram_apply, basis_eq_derivWord, basis_eq_derivWord]
  exact vacCoeff_prod_derivWord_mul a b _ _ _ _ (by push_cast; omega)

omit [IsDomain K] [Algebra ℚ K] in
/-- The coefficient of `ψ^t` in a sum of the form of `gram_mul_eq_sum`. -/
private theorem coeff_gram_sum {ι : Type*} [Fintype ι] (c : ι → Prop) [DecidablePred c] (u : ι → K) (S : Finset ℕ)
    (g : ℕ → K[X]) (v : ι → ℕ → K) (t : ℕ) :
    (∑ j, if c j then C (u j) * ∑ k ∈ S, g k * C (v j k) else 0).coeff t =
      ∑ j, if c j then u j * ∑ k ∈ S, (g k).coeff t * v j k else 0 := by
  rw [finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [coeff_C_mul, finsetSum_coeff]
    simp only [coeff_mul_C]
  · rw [Polynomial.coeff_zero]

/-- **The degree bound for the entries of the Gram matrix**: the entry of `m`, `m'` has degree at most
`(δ_m + δ_{m'})/2` in `ψ`. -/
theorem gram_coeff_eq_zero (hab : a * b ≠ 0) {d : ℕ} (m m' : WtIndex d) {t : ℕ}
    (ht : wMonDelta m.1 + wMonDelta m'.1 < 2 * t) : (gram K[X] (C a) (C b) X d m m').coeff t = 0 := by
  have h := congrArg (lcoeff K t) (gram_mul_eq_sum (a := a) (b := b) m m')
  rw [lcoeff_apply, lcoeff_apply, ← map_pow, coeff_mul_C, coeff_gram_sum] at h
  refine (mul_eq_zero.mp (h.trans (Finset.sum_eq_zero fun j _ => ?_))).resolve_right (pow_ne_zero _ hab)
  split_ifs
  · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => ?_)
    rcases lt_or_ge k t with hk | hk
    -- `C(λ, k)` has degree `k < t`
    · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_genChoose_lam a b k).trans_lt hk), zero_mul]
    -- `nilPow k` vanishes for `μ < 2k`
    · rw [Ser.nilPow_eq_zero_of_lt _ _ (by rw [topWeight_gramSpin]; unfold wMonDelta at ht; omega),
        Ser.coeff_zero, mul_zero]
  · rfl

end Entries

/-! ### The top coefficients of the entries -/

/-- The kernel of the generalized free fields with the signs and factorials of the top coefficients, for a letter
`v = ∂^r u_s` of `m` and a letter `u = ∂^{r'} u_t` of `m'` (the pairs `(s - 1, r)` and `(t - 1, r')`):
`(-1)^{s+r-1} k(v, u)/((s-1)! (t-1)!)`. -/
def gramPairQ (v u : ℕ × ℕ) : ℚ :=
  (-1) ^ (v.1 + v.2) * ((u.1.factorial : ℚ))⁻¹ * ((v.1.factorial : ℚ))⁻¹ * gffKernel v u

section Pairs

variable {K : Type*} [CommRing K] [Algebra ℚ K] (a b : K)

/-- The top pair coefficient `pairTop` of a creation letter `u = ∂^{r'} u_t` of `m'` and an annihilation letter
`v = ∂^r u_s` of `m` with the annihilation mode `j` of `v`: the exponents are `r'` and `-1 - (j - r)`. -/
def gramPT (u v : ℕ × ℕ) (j : ℕ) : K :=
  pairTop (a * b) (eps₃ a b) (u.1 + 1) (v.1 + 1) (u.2 : ℤ) (-1 - ((j : ℤ) - v.2))

/-- **The pair identity.** At the forced mode `j = w + w' - 1` of the letters `u = ∂^{r'} u_t` and `v = ∂^r u_s` of
weights `w' = t + r'` and `w = s + r`: `r'! · (-1)^r r! C(j, r) · pairTop = gramPairQ v u · (-ab) (-ε₃)^{s+t-2}`. -/
theorem gramPT_top (u v : ℕ × ℕ) :
    algebraMap ℚ K (u.2.factorial : ℚ) * algebraMap ℚ K ((-1) ^ v.2 * (v.2.factorial : ℚ) *
        ((u.1 + u.2 + v.1 + v.2 + 1).choose v.2 : ℚ)) * gramPT a b u v (u.1 + u.2 + v.1 + v.2 + 1) =
      algebraMap ℚ K (gramPairQ v u) * (-(a * b)) * (-(eps₃ a b)) ^ (u.1 + v.1) := by
  have hc : -1 - (((u.1 + u.2 + v.1 + v.2 + 1 : ℕ) : ℤ) - v.2) = -2 - (u.1 : ℤ) - v.1 - u.2 := by push_cast; ring
  have hp : pairCoeff (K := K) u.1 v.1 (u.2 : ℤ) (-2 - (u.1 : ℤ) - v.1 - u.2) =
      (-1) ^ v.1 * ((u.2 + 1).ascFactorial (u.1 + v.1 + 1) : K) := by
    rw [pairCoeff, ite_eq_left ⟨by positivity, by ring⟩, Int.toNat_natCast]
  rw [gramPT, pairTop, hc, Nat.add_sub_cancel, Nat.add_sub_cancel,
    show u.1 + 1 + (v.1 + 1) - 1 = u.1 + v.1 + 1 by omega, show u.1 + 1 + (v.1 + 1) - 2 = u.1 + v.1 by omega, hp]
  -- the factorials: `r'! (r'+1)⋯(j - r) = (j - r)!` and `C(j, r) r! (j - r)! = j!`
  have N1 : ((u.2.factorial : ℕ) : ℚ) * ((u.2 + 1).ascFactorial (u.1 + v.1 + 1) : ℕ) =
      ((u.2 + (u.1 + v.1 + 1)).factorial : ℕ) := by exact_mod_cast Nat.factorial_mul_ascFactorial _ _
  have N2 : (((u.1 + u.2 + v.1 + v.2 + 1).choose v.2 : ℕ) : ℚ) * (v.2.factorial : ℕ) *
      ((u.1 + u.2 + v.1 + v.2 + 1 - v.2).factorial : ℕ) = ((u.1 + u.2 + v.1 + v.2 + 1).factorial : ℕ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega)
  rw [show u.1 + u.2 + v.1 + v.2 + 1 - v.2 = u.2 + (u.1 + v.1 + 1) by omega, ← N1] at N2
  have key : (u.2.factorial : ℚ) * ((-1) ^ v.2 * (v.2.factorial : ℚ) * ((u.1 + u.2 + v.1 + v.2 + 1).choose v.2 : ℚ)) *
      ((((u.1.factorial * v.1.factorial * (u.1 + v.1 + 1) : ℕ) : ℚ))⁻¹ *
        ((-1) ^ v.1 * ((u.2 + 1).ascFactorial (u.1 + v.1 + 1) : ℚ))) = gramPairQ v u := by
    rw [gramPairQ, gffKernel, show v.1 + v.2 + u.1 + u.2 + 1 = u.1 + u.2 + v.1 + v.2 + 1 by ring, ← N2,
      show v.1 + u.1 + 1 = u.1 + v.1 + 1 by ring]
    push_cast
    have h1 : (u.1.factorial : ℚ) ≠ 0 := by positivity
    have h2 : (v.1.factorial : ℚ) ≠ 0 := by positivity
    have h3 : ((u.1 : ℚ) + v.1 + 1) ≠ 0 := by positivity
    field_simp
    ring
  rw [← key]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
  ring

/-- **The sum over the annihilation modes for one bijection `τ`** between the letters of two words of weight `d`:
only the modes `j_{τ i} = w'_i + w_{τ i} - 1` contribute, and the product of the pair coefficients is the product of
the kernels `gramPairQ`. -/
theorem gram_sum_bij (L L' : List (ℕ × ℕ)) {d : ℕ}
    (hw : ∑ i : Fin L.length, ((L.get i).1 + (L.get i).2 + 1) = d)
    (hw' : ∑ i : Fin L'.length, ((L'.get i).1 + (L'.get i).2 + 1) = d) (τ : Fin L'.length ≃ Fin L.length) :
    (∑ j : Fin L.length → Fin (2 * d + 1), if ∑ i, (((j i : ℕ) : ℤ) + 1) = 2 * (d : ℤ) - 1 + 1 then
        algebraMap ℚ K (gramPref L L' fun i => j i) * ∏ i, gramPT a b (L'.get i) (L.get (τ i)) (j (τ i)) else 0) =
      algebraMap ℚ K (∏ i, gramPairQ (L.get (τ i)) (L'.get i)) * (-(a * b)) ^ L'.length *
        (-(eps₃ a b)) ^ ((L'.map Prod.fst).sum + (L.map Prod.fst).sum) := by
  -- the forced annihilation modes `J k = w'_{τ⁻¹ k} + w_k - 1`
  set J : Fin L.length → ℕ := fun k =>
    (L'.get (τ.symm k)).1 + (L'.get (τ.symm k)).2 + (L.get k).1 + (L.get k).2 + 1 with hJ
  have hJlt : ∀ k, J k < 2 * d + 1 := fun k => by
    have h1 := Finset.single_le_sum (f := fun i => (L.get i).1 + (L.get i).2 + 1)
      (fun i _ => Nat.zero_le _) (Finset.mem_univ k)
    have h2 := Finset.single_le_sum (f := fun i => (L'.get i).1 + (L'.get i).2 + 1)
      (fun i _ => Nat.zero_le _) (Finset.mem_univ (τ.symm k))
    show (L'.get (τ.symm k)).1 + (L'.get (τ.symm k)).2 + (L.get k).1 + (L.get k).2 + 1 < 2 * d + 1
    omega
  obtain ⟨jτ, hjτ⟩ : ∃ jτ : Fin L.length → Fin (2 * d + 1), ∀ k, (jτ k : ℕ) = J k :=
    ⟨fun k => ⟨J k, hJlt k⟩, fun k => rfl⟩
  rw [Finset.sum_eq_single jτ]
  · -- the forced modes satisfy the condition on the sum of the modes
    have h : ∑ k, (J k + 1) = ∑ i, ((L'.get i).1 + (L'.get i).2 + 1) + ∑ k, ((L.get k).1 + (L.get k).2 + 1) := by
      rw [← Equiv.sum_comp τ.symm (fun i => (L'.get i).1 + (L'.get i).2 + 1), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hJ]
      ring
    have hsum : ∑ k, (((jτ k : ℕ) : ℤ) + 1) = 2 * (d : ℤ) - 1 + 1 := by
      simp only [hjτ]
      have h' : ∑ k, (((J k : ℕ) : ℤ) + 1) = ((∑ k, (J k + 1) : ℕ) : ℤ) := by push_cast; rfl
      rw [h', h, hw, hw']
      push_cast
      ring
    rw [ite_eq_left hsum]
    -- regroup the factors along `τ`
    have hwf : algebraMap ℚ K (wordFactorial L' : ℚ) = ∏ i, algebraMap ℚ K ((L'.get i).2.factorial : ℚ) := by
      rw [wordFactorial, ← map_prod, ← Fin.prod_univ_fun_getElem L' (fun x : ℕ × ℕ => x.2.factorial),
        Nat.cast_prod]
      simp only [List.get_eq_getElem]
    have hch : algebraMap ℚ K (∏ k, ((-1) ^ (L.get k).2 * ((L.get k).2.factorial : ℚ) *
        (((jτ k : ℕ)).choose (L.get k).2 : ℚ))) = ∏ i, algebraMap ℚ K ((-1) ^ (L.get (τ i)).2 *
          ((L.get (τ i)).2.factorial : ℚ) * ((J (τ i)).choose (L.get (τ i)).2 : ℚ)) := by
      rw [map_prod]
      simp only [hjτ]
      exact (Equiv.prod_comp τ (fun k => algebraMap ℚ K ((-1) ^ (L.get k).2 * ((L.get k).2.factorial : ℚ) *
        ((J k).choose (L.get k).2 : ℚ)))).symm
    rw [gramPref, map_mul, hwf, hch, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    have hpair : ∀ i, algebraMap ℚ K ((L'.get i).2.factorial : ℚ) * algebraMap ℚ K ((-1) ^ (L.get (τ i)).2 *
        ((L.get (τ i)).2.factorial : ℚ) * ((J (τ i)).choose (L.get (τ i)).2 : ℚ)) *
          gramPT a b (L'.get i) (L.get (τ i)) (jτ (τ i)) =
        algebraMap ℚ K (gramPairQ (L.get (τ i)) (L'.get i)) * (-(a * b)) *
          (-(eps₃ a b)) ^ ((L'.get i).1 + (L.get (τ i)).1) := fun i => by
      have h := gramPT_top a b (L'.get i) (L.get (τ i))
      rw [hjτ]
      simp only [hJ, Equiv.symm_apply_apply]
      exact h
    rw [Finset.prod_congr rfl fun i _ => hpair i, Finset.prod_mul_distrib, Finset.prod_mul_distrib, map_prod,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib]
    congr 2
    rw [Equiv.sum_comp τ (fun k => (L.get k).1)]
    simp only [List.get_eq_getElem]
    rw [Fin.sum_univ_fun_getElem L' (fun x : ℕ × ℕ => x.1), Fin.sum_univ_fun_getElem L (fun x : ℕ × ℕ => x.1)]
  · -- other modes: some pair coefficient vanishes
    intro j _ hj
    split_ifs
    · obtain ⟨k, hk⟩ : ∃ k, j k ≠ jτ k := by
        by_contra h
        push Not at h
        exact hj (_root_.funext h)
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ (τ.symm k)) ?_)
      rw [gramPT, pairTop, pairCoeff, ite_eq_right, mul_zero]
      rintro ⟨-, h⟩
      apply hk
      refine Fin.ext ?_
      simp only [Equiv.apply_symm_apply, Nat.add_sub_cancel] at h
      rw [hjτ]
      simp only [hJ]
      omega
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

end Pairs

/-- `(-x)^{n+p} (-x)^p (-y)^n = (xy)^n x^{2p}`. -/
private theorem neg_pow_gram {K : Type*} [CommRing K] (x y : K) (n p : ℕ) :
    (-x) ^ (n + p) * (-x) ^ p * (-y) ^ n = (x * y) ^ n * x ^ (p + p) := by
  have h1 : (-x) ^ (n + p) * (-x) ^ p = (-x) ^ n * (-x) ^ (p + p) := by rw [← pow_add, ← pow_add, add_assoc]
  rw [h1, Even.neg_pow ⟨p, rfl⟩ x, mul_right_comm, ← mul_pow, neg_mul_neg]

/-- The products of the kernels `gramPairQ` along the bijections sum to `gffTop`. -/
theorem sum_prod_gramPairQ {d : ℕ} (m m' : WtIndex d) :
    ∑ τ : Fin (wMonList m'.1).length ≃ Fin (wMonList m.1).length,
      ∏ i, gramPairQ ((wMonList m.1).get (τ i)) ((wMonList m'.1).get i) = gffTop d m m' := by
  have hw : ∑ i : Fin (wMonList m.1).length, (((wMonList m.1).get i).1 + ((wMonList m.1).get i).2 + 1) = d :=
    (sum_wLetter_weight m.1).trans m.2
  rw [gffTop, gffMatrix, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [gramPairQ, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, wLetter]
  -- the signs and the factorials, reindexed along `τ`
  have hs : ∑ i, (((wMonList m.1).get (τ i)).1 + ((wMonList m.1).get (τ i)).2) = d - (wMonList m.1).length := by
    rw [Equiv.sum_comp τ (fun k => ((wMonList m.1).get k).1 + ((wMonList m.1).get k).2)]
    have h1 : ∑ k, (((wMonList m.1).get k).1 + ((wMonList m.1).get k).2 + 1) =
        ∑ k, (((wMonList m.1).get k).1 + ((wMonList m.1).get k).2) + (wMonList m.1).length := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    omega
  have hD : ∀ m₀ : WMonomial, ∏ i, ((((wMonList m₀).get i).1.factorial : ℚ))⁻¹ = wMonFactInv m₀ := fun m₀ => by
    rw [wMonFactInv]
    simp only [List.get_eq_getElem]
    exact Fin.prod_univ_fun_getElem (wMonList m₀) (fun x : ℕ × ℕ => ((x.1.factorial : ℚ))⁻¹)
  rw [hs, hD, Equiv.prod_comp τ (fun k => ((((wMonList m.1).get k).1.factorial : ℚ))⁻¹), hD]
  ring

section Entries

variable {K : Type*} [CommRing K] [IsDomain K] [Algebra ℚ K] {a b : K}

/-- **The top coefficients of the entries of the Gram matrix**: the coefficient of `ψ^t`, `2t = δ_m + δ_{m'}`, is
`gffTop d m m' · σ₃^{f_m + f_{m'}}`. -/
theorem gram_coeff_top (hab : a * b ≠ 0) {d : ℕ} (m m' : WtIndex d) {t : ℕ}
    (ht : 2 * t = wMonDelta m.1 + wMonDelta m'.1) :
    (gram K[X] (C a) (C b) X d m m').coeff t =
      algebraMap ℚ K (gffTop d m m') * sigma₃ a b ^ (wMonSigmaExp m.1 + wMonSigmaExp m'.1) := by
  have hS : ∀ i, gramSpin (wMonList m.1) (wMonList m'.1) i + 1 ≠ 0 := fun i => Nat.succ_ne_zero _
  have hk : topWeight (fun i => gramSpin (wMonList m.1) (wMonList m'.1) i + 1) = 2 * t := by
    rw [topWeight_gramSpin, ht]
    unfold wMonDelta
    ring
  have h := congrArg (lcoeff K t) (gram_mul_eq_sum (a := a) (b := b) m m')
  rw [lcoeff_apply, lcoeff_apply, ← map_pow, coeff_mul_C, coeff_gram_sum] at h
  -- only `k = t` contributes: `C(λ, k)` has degree `k`, and `nilPow k` vanishes for `2k > μ = 2t`
  have hkt : ∀ j : Fin (wMonList m.1).length → Fin (2 * d + 1),
      ∑ k ∈ Finset.range (∑ i, (gramSpin (wMonList m.1) (wMonList m'.1) i + 1) + 1),
        (genChoose (lamOf (C a) (C b) (X : K[X])) k).coeff t *
          Ser.coeff (nilPow Ser.D Ser.invSq (Ser.const K _ (a * b)) (Ser.const K _ (eps₃ a b)) k
            fun i => gramSpin (wMonList m.1) (wMonList m'.1) i + 1)
            (gramExp (wMonList m.1) (wMonList m'.1) fun i => j i) =
      algebraMap ℚ K (t.factorial : ℚ)⁻¹ * (-(a * b)) ^ t *
        Ser.coeff (nilPow Ser.D Ser.invSq (Ser.const K _ (a * b)) (Ser.const K _ (eps₃ a b)) t
          fun i => gramSpin (wMonList m.1) (wMonList m'.1) i + 1)
          (gramExp (wMonList m.1) (wMonList m'.1) fun i => j i) := fun j => by
    rw [Finset.sum_eq_single t]
    · rw [coeff_genChoose_lam]
    · intro k _ hkt
      rcases lt_or_gt_of_ne hkt with hk' | hk'
      · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_genChoose_lam a b k).trans_lt hk'), zero_mul]
      · rw [Ser.nilPow_eq_zero_of_lt _ _ (by rw [hk]; omega), Ser.coeff_zero, mul_zero]
    · intro ht'
      exfalso
      refine ht' (Finset.mem_range.mpr ?_)
      have hle : topWeight (fun i => gramSpin (wMonList m.1) (wMonList m'.1) i + 1) ≤
          2 * ∑ i, (gramSpin (wMonList m.1) (wMonList m'.1) i + 1) := by
        rw [topWeight, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => Nat.sub_le _ _
      omega
  -- the top coefficients of the Wick powers: sums over the bijections
  have hcoef : ∀ j : Fin (wMonList m.1).length → Fin (2 * d + 1),
      algebraMap ℚ K (gramPref (wMonList m.1) (wMonList m'.1) fun i => j i) *
        (algebraMap ℚ K (t.factorial : ℚ)⁻¹ * (-(a * b)) ^ t *
          Ser.coeff (nilPow Ser.D Ser.invSq (Ser.const K _ (a * b)) (Ser.const K _ (eps₃ a b)) t
            fun i => gramSpin (wMonList m.1) (wMonList m'.1) i + 1)
            (gramExp (wMonList m.1) (wMonList m'.1) fun i => j i)) =
      (-(a * b)) ^ t * ∑ σ : Fin (wMonList m'.1).length ≃ Fin (wMonList m.1).length,
        algebraMap ℚ K (gramPref (wMonList m.1) (wMonList m'.1) fun i => j i) *
          ∏ i, gramPT a b ((wMonList m'.1).get i.rev) ((wMonList m.1).get (σ i)) (j (σ i)) := fun j => by
    by_cases hj : ∀ k, ((wMonList m.1).get k).2 ≤ (j k : ℕ)
    · have he₁ : ∀ i : Fin (wMonList m'.1).length,
          0 ≤ gramExp (wMonList m.1) (wMonList m'.1) (fun i => j i) (Fin.castAdd _ i) := fun i => by
        simp [gramExp]
      have he₂ : ∀ i : Fin (wMonList m.1).length,
          gramExp (wMonList m.1) (wMonList m'.1) (fun i => j i) (Fin.natAdd _ i) < 0 := fun i => by
        have := hj i
        simp only [gramExp, Fin.append_right]
        omega
      have hf : ∀ v X : K, algebraMap ℚ K (t.factorial : ℚ)⁻¹ * v * ((t.factorial : K) * X) = v * X :=
        fun v X => by
          rw [show algebraMap ℚ K (t.factorial : ℚ)⁻¹ * v * ((t.factorial : K) * X) =
            (algebraMap ℚ K (t.factorial : ℚ)⁻¹ * (t.factorial : K)) * (v * X) by ring, ← map_natCast (algebraMap ℚ K),
            ← map_mul, inv_mul_cancel₀ (by positivity), map_one, one_mul]
      rw [Ser.coeff_nilPow_top (a := (wMonList m'.1).length) (b := (wMonList m.1).length) (a * b) (eps₃ a b) _
        hS hk _ he₁ he₂, hf, ← Finset.mul_sum]
      simp only [gramSpin, gramExp, Fin.append_left, Fin.append_right, gramPT]
      ring
    · push Not at hj
      obtain ⟨k, hk⟩ := hj
      have h0 : gramPref (wMonList m.1) (wMonList m'.1) (fun i => j i) = 0 :=
        mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ k) (by
          rw [Nat.choose_eq_zero_of_lt hk, Nat.cast_zero, mul_zero]))
      simp only [h0, map_zero, zero_mul, Finset.sum_const_zero, mul_zero]
  -- exchange the sums, remove the reversal of the creation letters, and collapse the modes
  have h2 : (gram K[X] (C a) (C b) X d m m').coeff t * (a * b) ^ ((wMonList m'.1).length + (wMonList m.1).length) =
      (-(a * b)) ^ t * ∑ τ : Fin (wMonList m'.1).length ≃ Fin (wMonList m.1).length,
        ∑ j : Fin (wMonList m.1).length → Fin (2 * d + 1), if ∑ i, (((j i : ℕ) : ℤ) + 1) = 2 * (d : ℤ) - 1 + 1 then
          algebraMap ℚ K (gramPref (wMonList m.1) (wMonList m'.1) fun i => j i) *
            ∏ i, gramPT a b ((wMonList m'.1).get i) ((wMonList m.1).get (τ i)) (j (τ i)) else 0 := by
    rw [h, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [hkt, hcoef]
      congr 1
      refine Fintype.sum_equiv (Equiv.equivCongr Fin.revPerm (Equiv.refl _)) _ _ fun σ => ?_
      congr 1
      refine Fintype.prod_equiv Fin.revPerm _ _ fun i => ?_
      simp [Equiv.equivCongr]
    · rw [Finset.sum_const_zero, mul_zero]
  rw [Finset.sum_congr rfl fun τ _ => gram_sum_bij a b _ _ ((sum_wLetter_weight m.1).trans m.2)
    ((sum_wLetter_weight m'.1).trans m'.2) τ, ← Finset.sum_mul, ← Finset.sum_mul, ← map_sum,
    sum_prod_gramPairQ] at h2
  -- cancel `(ab)ⁿ`
  refine mul_right_cancel₀ (pow_ne_zero ((wMonList m'.1).length + (wMonList m.1).length) hab) (h2.trans ?_)
  by_cases h0 : gffTop d m m' = 0
  · simp only [h0, map_zero, zero_mul, mul_zero]
  -- otherwise both monomials have the same number of letters
  have hl : (wMonList m.1).length = (wMonList m'.1).length := by
    by_contra hl
    exact h0 (by rw [gffTop, gffMatrix_eq_zero_of_length_ne hl, mul_zero])
  have ht' : t = (wMonSigmaExp m'.1 + wMonSigmaExp m.1) + (wMonList m'.1).length := by
    rw [wMonDelta_eq, wMonDelta_eq, hl] at ht
    omega
  have hfin : (-(a * b)) ^ t * ((-(a * b)) ^ (wMonList m'.1).length * (-eps₃ a b) ^
      ((List.map Prod.fst (wMonList m'.1)).sum + (List.map Prod.fst (wMonList m.1)).sum)) =
      sigma₃ a b ^ (wMonSigmaExp m.1 + wMonSigmaExp m'.1) *
        (a * b) ^ ((wMonList m'.1).length + (wMonList m.1).length) := by
    rw [ht', hl, sigma₃, ← mul_assoc]
    unfold wMonSigmaExp
    rw [neg_pow_gram, add_comm (List.map Prod.fst (wMonList m.1)).sum]
  calc _ = algebraMap ℚ K (gffTop d m m') * ((-(a * b)) ^ t * ((-(a * b)) ^ (wMonList m'.1).length *
        (-eps₃ a b) ^ ((List.map Prod.fst (wMonList m'.1)).sum + (List.map Prod.fst (wMonList m.1)).sum))) := by
        ring
    _ = _ := by rw [hfin]; ring

end Entries

/-! ### The leading coefficient of the vacuum Kac determinant -/

/-- The degree of the vacuum Kac determinant of weight `d` in `ψ`: `∑_m δ_m` over the monomials of weight `d`. -/
def kacTop (d : ℕ) : ℕ := ∑ m : WtIndex d, wMonDelta m.1

/-- The exponent of `σ₃` in the leading coefficient of the vacuum Kac determinant: `2 ∑_m f_m`. -/
def kacExp (d : ℕ) : ℕ := ∑ m : WtIndex d, 2 * wMonSigmaExp m.1

/-- The rational number `c_d` in the leading coefficient of the vacuum Kac determinant. -/
def kacConst (d : ℕ) : ℚ :=
  (∏ m : WtIndex d, ((-1) ^ (d - (wMonList m.1).length) * wMonFactInv m.1 ^ 2)) * (gffMatrix d).det

/-- **The constant `c_d` is not zero.** -/
theorem kacConst_ne_zero (d : ℕ) : kacConst d ≠ 0 := by
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ => mul_ne_zero (pow_ne_zero _ (by norm_num))
    (pow_ne_zero _ ?_)) (det_gffMatrix_ne_zero d)
  unfold wMonFactInv
  exact List.prod_ne_zero (by simp [Nat.factorial_ne_zero])

/-- The determinant of the matrix `gffTop`, the top coefficients without the powers of `σ₃`, is `c_d`. -/
theorem det_gffTop (d : ℕ) : (Matrix.of (gffTop d)).det = kacConst d := by
  have h : Matrix.of (gffTop d) = Matrix.diagonal (fun m : WtIndex d => (-1) ^ (d - (wMonList m.1).length) *
      wMonFactInv m.1) * gffMatrix d * Matrix.diagonal (fun m => wMonFactInv m.1) := by
    ext m m'
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, gffTop]
    ring
  rw [h, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, kacConst, mul_right_comm,
    ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun m _ => by ring

/-- **The leading coefficient of the vacuum Kac determinant**. Over
`K[X]` with `ε₁ = a`, `ε₂ = b`, `ab ≠ 0` and `ψ = X`, the vacuum Kac determinant of weight `d` has degree at most
`kacTop d` in `ψ`, and its coefficient of degree `kacTop d` is `c_d σ₃^{e_d}` with `c_d = kacConst d ≠ 0` and
`e_d = kacExp d`. -/
theorem gram_det_top {K : Type*} [CommRing K] [IsDomain K] [Algebra ℚ K] {a b : K} (hab : a * b ≠ 0) (d : ℕ) :
    (∀ t, kacTop d < t → (gram K[X] (C a) (C b) X d).det.coeff t = 0) ∧
      (gram K[X] (C a) (C b) X d).det.coeff (kacTop d) = algebraMap ℚ K (kacConst d) * sigma₃ a b ^ kacExp d := by
  obtain ⟨h1, h2⟩ := coeff_det_top (gram K[X] (C a) (C b) X d) (fun m => wMonDelta m.1)
    (fun m m' _ ht => gram_coeff_eq_zero hab m m' ht)
  refine ⟨h1, ?_⟩
  -- the matrix of the top coefficients is `diag(σ₃^f) · gffTop · diag(σ₃^f)`
  have htop : (Matrix.of fun m m' : WtIndex d => if Even (wMonDelta m.1 + wMonDelta m'.1) then
      (gram K[X] (C a) (C b) X d m m').coeff ((wMonDelta m.1 + wMonDelta m'.1) / 2) else 0) =
      Matrix.diagonal (fun m : WtIndex d => sigma₃ a b ^ wMonSigmaExp m.1) *
        (algebraMap ℚ K).mapMatrix (Matrix.of (gffTop d)) *
          Matrix.diagonal (fun m => sigma₃ a b ^ wMonSigmaExp m.1) := by
    ext m m'
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply]
    split_ifs with he
    · rw [gram_coeff_top hab m m' (Nat.two_mul_div_two_of_even he), pow_add]
      ring
    · -- for odd `δ_m + δ_{m'}` the numbers of letters differ
      have hl : (wMonList m.1).length ≠ (wMonList m'.1).length := fun hl => he ⟨wMonSigmaExp m.1 +
        wMonSigmaExp m'.1 + (wMonList m.1).length, by rw [wMonDelta_eq, wMonDelta_eq, hl]; ring⟩
      rw [gffTop, gffMatrix_eq_zero_of_length_ne hl, mul_zero, map_zero, mul_zero, zero_mul]
  rw [kacTop, h2, htop, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, ← RingHom.map_det, det_gffTop,
    Finset.prod_pow_eq_pow_sum, kacExp, ← Finset.mul_sum, pow_mul]
  ring

end W1Infinity.W1Inf
