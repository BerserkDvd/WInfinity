module

public import W1Infinity.BRST.Hook.Basic
public import W1Infinity.BRST.Hook.HattedCurrents
public import W1Infinity.BRST.Sum

import W1Infinity.BRST.Hook.TraceForm
import Mathlib.Tactic.Ring

/-!
# The operator products of the hatted currents and the ghosts `c`

In the BRST complex `V^Ψ(𝔤𝔩(M+n|L)) ⊗ ghosts(𝔪)` every matrix unit `x` has the hatted current
`Ê_x = E_x + (-1)^{|x|} ∑_i b_{[x,i]} c^i` (`hat`). Let `𝔭` be the subalgebra of the matrix units of degree `≤ 0`.

* `hat_hasOPE`: the hatted currents of `𝔭` have the operator products `negOPE p q Ψ`,

      Ê_x(z)Ê_y(w) ~ k(x,y)/(z-w)² + Ê_{[x,y]}(w)/(z-w).

  The form `k` is `columnForm`: it is zero except for two matrix units in the same column. For a column `i ≠ q`, which
  has one row, `k(E_ii,E_ii) = Ψ`, and in the column `q` it is the form of the level `Ψ` of `𝔤𝔩(M+1|L)`.
* `extOPE`, `ext_hasOPE`: the operator products of the hatted currents of `𝔭` and of the ghosts `c`. The ghosts `c`
  transform in the representation of `𝔭` that is dual to `𝔤/𝔭`.
* `hatForm`: the coefficient of the vacuum in `Ê_x₍₁₎Ê_y` for two arbitrary matrix units (`hat_one`). It is the sum of
  the form of the level `Ψ` and of the supertrace `posTrace` of `ad x ad y` on the matrix units of positive degree.
  `hatForm_eq_columnForm` and `hatForm_pos` are its values for `x, y ∈ 𝔭` and for `x ∈ 𝔪`, `y ∈ 𝔭`.

*Proof.* The matrix units of positive degree are a basis of the module `𝔤/𝔭` of `𝔭`, and the second term of `Ê_x` is
the ghost current of this module. So `hookData` puts the complex into the general framework of `HattedCurrents`, which
gives the simple poles, and the double poles up to the calculation of the supertrace. This calculation is done in
`TraceForm`: the supertrace is `N str(xy) - str(x) str(y)`, where the second term is present only for different
columns, and where `N` is the superdimension of the space of the rows outside of the column of `x`. Therefore the
superdimension in the form `(Ψ - d) str(xy) + str(x) str(y)` of the level `Ψ` is replaced by the superdimension of the
column.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra W1Infinity.VOA.CosetInvariants LinearOPE
open Cohomology.GlSuper (gl glForm glCurrents)

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (p : I → Parity)
  (q : Fin n) (Ψ : K)

/-! ### The hatted currents of the general theory -/

/-- The currents and the ghosts in the BRST complex as an instance of the general construction of hatted currents in
`HattedCurrents`. By definition the hatted currents of this instance are the vectors `hat p q Ψ x`. -/
def hookData : Hatted.HatData (glForm K (rowParity (n := n) p) (Ψ - sdim K (rowParity (n := n) p)) 1) (deg q)
    (fun _ _ _ => deg_of_ne_zero p q) (HookComplex p q Ψ) where
  F := hookGhosts p q Ψ
  Y := glCurrents (hookCurr_hasOPE p q Ψ)
  bY := b_hookCurr p q Ψ
  cY := c_hookCurr p q Ψ

/-! ### The form -/

/-- **The form of the hatted currents** for two arbitrary matrix units: the sum of the form
`(Ψ - d) str(xy) + str(x) str(y)` of the level `Ψ` and of the supertrace of `ad x ad y` on the matrix units of positive
degree, where only the components of positive degree of the intermediate vectors are taken (`Hatted.posTrace`). -/
def hatForm (x y : Row n I × Row n I) : K :=
  (glForm K (rowParity (n := n) p) (Ψ - sdim K (rowParity (n := n) p)) 1).B x y +
    Hatted.posTrace (gl K (rowParity p)) (deg q) x y

/-- `Ê_x₍₁₎Ê_y` is the multiple `hatForm x y` of the vacuum. -/
theorem hat_one (x y : Row n I × Row n I) :
    prod (𝕜 := K) 1 (hat p q Ψ x) (hat p q Ψ y) = hatForm p q Ψ x y • vac (𝕜 := K) :=
  ((hookData p q Ψ).hat_pos x y 1 le_rfl).trans (ite_eq_left rfl)

/-- The row `r` belongs to a column on one side of both columns of the matrix unit `x`. -/
private abbrev Outside (x : Row n I × Row n I) (r : Row n I) : Prop :=
  (col q x.1 < col q r ∧ col q x.2 < col q r) ∨ (col q r < col q x.1 ∧ col q r < col q x.2)

omit [Algebra ℚ K] in
/-- The form of the hatted currents, expressed by supertraces. -/
private theorem hatForm_eq (x y : Row n I × Row n I) : hatForm p q Ψ x y =
    strForm (rowParity p) x y * (Ψ - ∑ r : Row n I, if Outside q x r then 0 else sgn K (rowParity p r)) +
      if col q x.1 = col q y.1 then strace (rowParity p) x * strace (rowParity p) y else 0 := by
  have h1 := Hatted.posTrace_gl (𝕜 := K) (p := rowParity (n := n) p) (fun r => ((col q r : ℕ) : ℤ)) x y
  simp only [Nat.cast_lt, Fin.val_fin_lt, Nat.cast_inj, Fin.val_inj] at h1
  have h2 : sdim K (rowParity (n := n) p) = (∑ r : Row n I, if Outside q x r then sgn K (rowParity p r) else 0) +
      ∑ r : Row n I, if Outside q x r then 0 else sgn K (rowParity p r) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
  change (Ψ - _) * _ + 1 * (_ * _) + _ = _
  rw [h2]
  refine (congrArg _ h1).trans ?_
  split_ifs <;> ring

omit [Algebra ℚ K] in
/-- **The form of the hatted currents** of two matrix units of degree `≤ 0` is `columnForm`. -/
theorem hatForm_eq_columnForm {x y : Row n I × Row n I} (hx : deg q x ≤ 0) (hy : deg q y ≤ 0) :
    hatForm p q Ψ x y = columnForm p q Ψ x y := by
  obtain ⟨r, s⟩ := x
  obtain ⟨t, u⟩ := y
  rw [hatForm_eq, columnForm]
  unfold deg at hx hy ⊢
  dsimp only at hx hy ⊢
  by_cases h : s = t ∧ r = u
  · obtain ⟨rfl, rfl⟩ := h
    have h1 : col q r = col q s := Fin.ext (by omega)
    rw [ite_eq_left h1, ite_eq_left (by rw [h1]; simp), columnDim_eq_sum p q (col q r)]
    -- the rows outside of the column of `r` are missing
    have h2 : ∀ r' : Row n I, (if Outside q (r, s) r' then 0 else sgn K (rowParity p r')) =
        if col q r' = col q r then sgn K (rowParity p r') else 0 := fun r' => by
      rcases lt_trichotomy (col q r') (col q r) with h | h | h
      · rw [ite_eq_left (Or.inr ⟨h, h1 ▸ h⟩), ite_eq_right h.ne]
      · rw [ite_eq_left h, ite_eq_right]
        rintro (h2 | h2)
        · exact absurd h2.1 (h ▸ lt_irrefl _)
        · exact absurd h2.1 (h ▸ lt_irrefl _)
      · rw [ite_eq_left (Or.inl ⟨h, h1 ▸ h⟩), ite_eq_right h.ne']
    simp only [h2]
    ring
  · rw [strForm, ite_eq_right h, zero_mul, zero_add, mul_zero, zero_add]
    by_cases h1 : r = s ∧ t = u
    · obtain ⟨rfl, rfl⟩ := h1
      simp only [sub_self, true_and]
    · have h2 : (strace (rowParity p) (r, s) * strace (rowParity p) (t, u) : K) = 0 := by
        by_cases h3 : r = s
        · rw [strace, strace, ite_eq_right fun h4 => h1 ⟨h3, h4⟩, mul_zero]
        · rw [strace, ite_eq_right h3, zero_mul]
      rw [h2, ite_self, ite_self]

omit [Algebra ℚ K] in
/-- The form of the hatted currents for a matrix unit `a` of positive degree and a matrix unit `E_rs` of degree `≤ 0`.
It is zero except for `a = E_sr`. Then it is `(-1)^s` times the difference of `Ψ` and the superdimension of the space
of the rows in the columns from `col s` to `col r`. -/
theorem hatForm_pos {r s : Row n I} (h : deg q (r, s) ≤ 0) (a : Pos I q) : hatForm p q Ψ a.1 (r, s) =
    if a.1 = (s, r) then sgn K (rowParity p s) *
      (Ψ - ∑ t, if deg q (r, t) ≤ 0 ∧ deg q (t, s) ≤ 0 then sgn K (rowParity p t) else 0) else 0 := by
  obtain ⟨⟨i, j⟩, ha⟩ := a
  rw [hatForm_eq]
  have h1 : (strace (rowParity p) (i, j) : K) = 0 := ite_eq_right fun h1 => by
    dsimp only at h1
    unfold deg at ha
    rw [h1, sub_self] at ha
    exact lt_irrefl _ ha
  rw [h1, zero_mul, ite_self, add_zero]
  by_cases h2 : (i, j) = (s, r)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    rw [ite_eq_left rfl, strForm, ite_eq_left ⟨rfl, rfl⟩]
    congr 2
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold deg at h ha ⊢
    dsimp only at h ha ⊢
    by_cases h3 : (col q t : ℤ) - (col q j : ℤ) ≤ 0 ∧ (col q i : ℤ) - (col q t : ℤ) ≤ 0
    · rw [ite_eq_left h3, ite_eq_right]
      simp only [Outside, Fin.lt_def]
      omega
    · rw [ite_eq_right h3, ite_eq_left]
      simp only [Outside, Fin.lt_def]
      omega
  · rw [ite_eq_right h2, strForm, ite_eq_right fun h3 => h2 (Prod.ext h3.2 h3.1), zero_mul]

/-! ### The operator products of the hatted currents -/

/-- **The operator products of the hatted currents** of the matrix units of degree `≤ 0` are those of the list `negOPE`.
The brackets are those of `𝔭`, and the form is `columnForm`. -/
theorem hat_hasOPE : HasOPE (negOPE p q Ψ) fun x : Neg I q => hat p q Ψ x.1 where
  homog x := (hookData p q Ψ).hat_par x.1
  zero x y := by
    rw [linComb_negOPE p q Ψ x y (hat p q Ψ), show (negOPE p q Ψ).simple x y = 0 from rfl, zero_smul, add_zero]
    exact ((hookData p q Ψ).hat_zero x.2 y.2).trans (Cohomology.GlSuper.sum_bracket K (rowParity p) x.1 y.1 _)
  one x y := (hat_one p q Ψ x.1 y.1).trans (congrArg (· • _) (hatForm_eq_columnForm p q Ψ x.2 y.2))
  ge_two x y m hm := by
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m)
    exact ((hookData p q Ψ).hat_pos x.1 y.1 k (by omega)).trans (ite_eq_right (by omega))

/-! ### The ghosts `c` -/

omit [Algebra ℚ K] in
/-- The coefficients in the products of the hatted currents and the ghosts preserve the parity. -/
private theorem ghost_par {x : Neg I q} {a i : Pos I q} (h : (gl K (rowParity (n := n) p)).f x.1 i.1 a.1 ≠ 0) :
    (posLie K p q).ghostPar i = (negOPE p q Ψ).par x + (posLie K p q).ghostPar a := by
  have h1 := (gl K (rowParity (n := n) p)).hom _ _ _ h
  change (gl K (rowParity (n := n) p)).par i.1 + Parity.odd = (gl K (rowParity (n := n) p)).par x.1 +
    ((gl K (rowParity (n := n) p)).par a.1 + Parity.odd)
  rw [h1]
  cases (gl K (rowParity (n := n) p)).par x.1 <;> cases (gl K (rowParity (n := n) p)).par i.1 <;> rfl

/-- **The operator products of the hatted currents `Ê_x`, `x ∈ 𝔭`, and of the ghosts `c^a`, `a ∈ 𝔪`.** The ghosts have
regular products with each other, and `Ê_x₍₀₎c^a = -(-1)^{|x||a|} ∑_i f_xi^a c^i`, where `i` runs over `𝔪`. So the
ghosts `c` transform in the representation of `𝔭` that is dual to `𝔤/𝔭`. -/
def extOPE : LinearOPE K (Neg I q ⊕ Pos I q) where
  par := Sum.elim (negOPE p q Ψ).par (posLie K p q).ghostPar
  lin
    | .inl x, .inl y => ((negOPE p q Ψ).lin x y).mapDomain .inl
    | .inl x, .inr a => Finsupp.equivFunOnFinite.symm fun i => i.elim (fun _ => 0) fun i =>
        -(Parity.koszulSign K ((negOPE p q Ψ).par x) ((posLie K p q).par a) *
          (gl K (rowParity (n := n) p)).f x.1 i.1 a.1)
    | .inr a, .inl x => Finsupp.equivFunOnFinite.symm fun i => i.elim (fun _ => 0) fun i =>
        sgn K ((negOPE p q Ψ).par x) * (gl K (rowParity (n := n) p)).f x.1 i.1 a.1
    | .inr _, .inr _ => 0
  simple _ _ := 0
  double
    | .inl x, .inl y => (negOPE p q Ψ).double x y
    | _, _ => 0
  lin_par x y z hz := by
    classical
    rcases x with x | a <;> rcases y with y | b
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hz)
      exact (negOPE p q Ψ).lin_par x y w hw
    · rcases z with z | i
      · exact absurd rfl (Finsupp.mem_support_iff.mp hz)
      · exact ghost_par p q Ψ fun h => Finsupp.mem_support_iff.mp hz <| by
          change -(_ * _) = (0 : K)
          rw [h, mul_zero, neg_zero]
    · rcases z with z | i
      · exact absurd rfl (Finsupp.mem_support_iff.mp hz)
      · refine (ghost_par p q Ψ fun h => Finsupp.mem_support_iff.mp hz <| ?_).trans (Parity.add_comm _ _)
        change _ * _ = (0 : K)
        rw [h, mul_zero]
    · exact absurd rfl (Finsupp.mem_support_iff.mp hz)
  simple_par _ _ _ := rfl
  double_par x y h := by
    rcases x with x | a <;> rcases y with y | b
    · exact (negOPE p q Ψ).double_par x y h
    · rfl
    · rfl
    · rfl

omit [Algebra ℚ K] [DecidableEq I] in
/-- A combination of the hatted currents and the ghosts that contains only ghosts. -/
private theorem linComb_ghost {M : Type*} [AddCommGroup M] [Module K M] (u : Pos I q → K) (v : Neg I q → M)
    (w : Pos I q → M) : Finsupp.linearCombination K (Sum.elim v w)
      (Finsupp.equivFunOnFinite.symm fun i : Neg I q ⊕ Pos I q => i.elim (fun _ => 0) u) = ∑ i, u i • w i := by
  rw [linComb_univ, Fintype.sum_sum_type]
  simp

/-- **The hatted currents of `𝔭` and the ghosts `c`** in the BRST complex have the operator products `extOPE`. -/
theorem ext_hasOPE : HasOPE (extOPE p q Ψ) (Sum.elim (fun x : Neg I q => hat p q Ψ x.1) (hookGhosts p q Ψ).c) where
  homog := by
    rintro (x | a)
    · exact (hat_hasOPE p q Ψ).homog x
    · exact (hookGhosts p q Ψ).c_par a
  zero := by
    rintro (x | a) (y | b)
    · refine ((hat_hasOPE p q Ψ).zero x y).trans ?_
      change _ = Finsupp.linearCombination K _ (Finsupp.mapDomain _ _) + _
      rw [Finsupp.linearCombination_mapDomain]
      rfl
    · refine ((hookData p q Ψ).hat_c x.1 b 0).trans ?_
      change _ = Finsupp.linearCombination K _ (Finsupp.equivFunOnFinite.symm _) + (0 : K) • _
      rw [ite_eq_left rfl, zero_smul, add_zero, linComb_ghost, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, neg_mul]
      rfl
    · refine ((hookData p q Ψ).c_hat y.1 a 0).trans ?_
      change _ = Finsupp.linearCombination K _ (Finsupp.equivFunOnFinite.symm _) + (0 : K) • _
      rw [ite_eq_left rfl, zero_smul, add_zero, linComb_ghost, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, sgn_eq]
      rfl
    · refine ((hookGhosts p q Ψ).cc a b 0).trans ?_
      change _ = Finsupp.linearCombination K _ 0 + (0 : K) • _
      rw [map_zero, zero_smul, add_zero]
  one := by
    rintro (x | a) (y | b)
    · exact (hat_hasOPE p q Ψ).one x y
    · exact ((hookData p q Ψ).hat_c x.1 b 1).trans (zero_smul K _).symm
    · exact ((hookData p q Ψ).c_hat y.1 a 1).trans (zero_smul K _).symm
    · exact ((hookGhosts p q Ψ).cc a b 1).trans (zero_smul K _).symm
  ge_two := by
    rintro (x | a) (y | b) m hm
    · exact (hat_hasOPE p q Ψ).ge_two x y m hm
    all_goals obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m)
    · exact ((hookData p q Ψ).hat_c x.1 b k).trans (ite_eq_right (by omega))
    · exact ((hookData p q Ψ).c_hat y.1 a k).trans (ite_eq_right (by omega))
    · exact (hookGhosts p q Ψ).cc a b k

end W1Infinity.BRST.Hook
