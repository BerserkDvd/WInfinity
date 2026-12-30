module

public import W1Infinity.BRST.SpectralFlow.Count.InverseHoles

import Mathlib.Tactic.LinearCombination

/-!
# The super local duality with signs

Let `V` be the defining representation of `𝔤𝔩(M|L)`, with the basis `y_c`, `c ∈ I`, in the fixed order of `I`. The top
local cohomology of `Sym(V)` along its even variables is `H = 𝓛/𝒫`: `𝓛` is spanned by the Laurent monomials
`∏ y_c^{k_c}` (`k_c ∈ ℤ` for even `c`, `k_c ∈ {0, 1}` for odd `c`), on which `E_ab` acts by `y_a ∂/∂y_b` with the
formulas of `mulVar` and `derVar`, and `𝒫` is spanned by the monomials in which an even variable has an exponent `≥ 0`.
The classes of dual degree `b` have the basis

    ω_e = ∏_{c even} y_c^{-e_c-1} ∏_{c odd} y_c^{1-e_c},     e ∈ SymIndex p b.

* `topLocRep K p b`: **the representation of `𝔤𝔩(M|L)` on the classes `ω_e`**, with the parity `|ω_e| = |e|`, the
  number of the odd indices with `e_c = 1` modulo two (the parity of the Laurent monomial plus `L`).
* `isHom_topLocRep_holeRep`, `topLocToHole_bijective`: **Local duality with signs**: the map
  `Φ(ω_e) = τ(e) e^*`, `τ(e) = (-1)^{∑_{c ∈ S} (pos(c) + 1) - |S|(|S| - 1)/2}` (`topLocToHole`), is an isomorphism of
  representations from `topLocRep K p b` to `holeRep K p b = Sym^b(V)^* ⊗ (-str)`. Here `S` is the set of the odd
  indices with `e_c = 1`, and `pos(c)` is the number of the odd indices before `c`.
* `exists_dualLettersEquiv`: **the same in the dual letters**: `Ξ(ω_e) = ∏_{c ∈ S} (-1)^{pos(c)+1} x^e/e!` is an
  isomorphism from `topLocRep K p b` to `Sym^b(V^*) ⊗ (-str)`, where `Sym^b(V^*)` is the twist of `Sym^b(V)` by minus
  the supertranspose, and `e! = ∏_{c even} e_c!`.

Here `Φ(ω)(f) = (-1)^{|f|} Res(f ω)`, where `Res` is the coefficient of `ω_0`. Without the sign `(-1)^{|f|}` the map is
not equivariant for `M, L, b > 0`. For `L = 0` the signs are trivial and the first statement is `holeRep_act_of_even`.

*Proof.* For `a ≠ b` the matrix unit `E_ab` maps `ω_e` to a multiple of `ω_{e'}`, `e' = e - ε_a + ε_b`, and in
`holeRep` and in `Sym^b(V^*) ⊗ (-str)` it connects the same pairs of basis vectors. So the diagonal maps `Φ` and `Ξ`
commute with `E_ab` if the matrix entries satisfy one identity for every pair `e = f + ε_a`, `e' = f + ε_b`
(`topSign_mul_topAct`, and the same for `Ξ`). All signs in it are powers of `-1`: the signs of `mulVar` and `derVar`
count the odd variables before `a` and `b` with the exponent one, those of the Laurent action count the odd variables
before `a` and `b` with the exponent zero, the dual contributes `(-1)^{|S|}`, and `τ` changes by
`(-1)^{pos(c) + 1 + |S|}` if an odd index `c` is added to `S`. The identity is then a congruence modulo two between
these numbers, proved separately for the four parities of `a` and `b`. In `Ξ` the factorials `e!` compensate the
factors `e_b + 1` and `e_a` of the derivatives. For `a = b` all three actions multiply by the Laurent exponent of `y_a`,
which is the weight of `e^*` in both targets (`topAct_diag`). A diagonal map with entries different from zero is
bijective, so the commutation relations of the classes `ω_e` follow from those of `holeRep` (`act_lin_of_diag`), and
since the parities agree both maps are isomorphisms of representations. Here the field has characteristic zero, and the
numbers `M`, `L` and `b` are arbitrary.
-/

@[expose] public section

noncomputable section

universe u

namespace VertexAlgebraTools.GlRep

open W1Infinity W1Infinity.BRST LinearOPE

/-! ### Diagonal maps -/

section Diagonal

variable {K : Type*} [Field K] {I : Type*} [DecidableEq I] {p : I → Parity} {J : Type*}

/-- The diagonal map with the entries `s j` multiplies the coordinate of the basis vector `j` by `s j`. -/
theorem diagMap_apply (s : J → K) (v : J →₀ K) (j : J) :
    Finsupp.linearCombination K (fun i => Finsupp.single i (s i)) v j = s j * v j := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, Finsupp.add_apply, hu, hv, mul_add]
  | single i c =>
    rw [Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul]
    simp only [Finsupp.single_apply]
    split_ifs with h
    · subst h; ring
    · ring

/-- A diagonal map whose entries are different from zero is bijective. -/
theorem bijective_diagMap {s : J → K} (hs : ∀ j, s j ≠ 0) :
    Function.Bijective (Finsupp.linearCombination K fun i => Finsupp.single i (s i)) := by
  refine ⟨fun u v h => Finsupp.ext fun j => mul_left_cancel₀ (hs j) ?_, fun v =>
    ⟨Finsupp.linearCombination K (fun i => Finsupp.single i (s i)⁻¹) v, Finsupp.ext fun j => ?_⟩⟩
  · rw [← diagMap_apply s u j, ← diagMap_apply s v j, h]
  · rw [diagMap_apply, diagMap_apply, ← mul_assoc, mul_inv_cancel₀ (hs j), one_mul]

/-- The diagonal map with the entries `s j` maps the action of the matrix units by `act` to the action of `ρ` if
`s i act_x(j, i) = s j ρ_x(j, i)` for all matrix entries. -/
private theorem diagMap_linComb (ρ : GlRep K p J) {act : I × I → J → J →₀ K} {s : J → K}
    (h : ∀ x j i, s i * act x j i = s j * ρ.act x j i) (x : I × I) (v : J →₀ K) :
    Finsupp.linearCombination K (fun i => Finsupp.single i (s i)) (Finsupp.linearCombination K (act x) v) =
      ρ.op x (Finsupp.linearCombination K (fun i => Finsupp.single i (s i)) v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | single k c =>
    have h2 : Finsupp.linearCombination K (fun i => Finsupp.single i (s i)) (Finsupp.single k c) =
        Finsupp.single k (s k * c) := by
      rw [Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul, mul_comm]
    rw [h2, Finsupp.linearCombination_single, map_smul, op_single]
    ext i
    rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, diagMap_apply, h]
    ring

/-- **Commutation relations from a diagonal map.** If a diagonal map with entries different from zero transforms the
matrix entries `act x j i` into the matrix entries of a representation `ρ`, then the operators of `act` satisfy the
commutation relations of `𝔤𝔩(I)`. -/
theorem act_lin_of_diag (ρ : GlRep K p J) {act : I × I → J → J →₀ K} {s : J → K} (hs : ∀ j, s j ≠ 0)
    (h : ∀ x j i, s i * act x j i = s j * ρ.act x j i) (x y : I × I) (j : J) :
    Finsupp.linearCombination K (fun c => act c j) (glBracket p x y) =
      Finsupp.linearCombination K (act x) (act y j) -
        glSign K p x y • Finsupp.linearCombination K (act y) (act x j) := by
  have h1 : ∀ x j, Finsupp.linearCombination K (fun i => Finsupp.single i (s i)) (act x j) = s j • ρ.act x j :=
    fun x j => Finsupp.ext fun i => by rw [diagMap_apply, Finsupp.smul_apply, smul_eq_mul, h]
  refine (bijective_diagMap hs).1 ?_
  rw [map_sub, map_smul, diagMap_linComb ρ h, diagMap_linComb ρ h, h1, h1, map_smul, map_smul, map_linComb]
  simp only [h1]
  rw [linComb_smul, ρ.act_lin x y j, smul_sub, smul_comm (s j) (glSign K p x y)]
  rfl

/-- **Homomorphisms from a diagonal map.** If a diagonal map transforms the matrix entries of `ρ'` into those of `ρ`,
and if the parities of the basis vectors agree, then it is a homomorphism from `ρ'` to `ρ`. -/
theorem isHom_diagMap {ρ' ρ : GlRep K p J} {s : J → K} (h : ∀ x j i, s i * ρ'.act x j i = s j * ρ.act x j i)
    (hpar : ∀ j, ρ'.par j = ρ.par j) :
    ρ'.IsHom ρ (Finsupp.linearCombination K fun i => Finsupp.single i (s i)) where
  map_op x v := diagMap_linComb ρ h x v
  map_sign v := Finsupp.ext fun i => by
    rw [diagMap_apply, signOp_apply, signOp_apply, diagMap_apply, hpar]
    ring

end Diagonal

variable (K : Type*) [Field K] [CharZero K] {I : Type u} [Fintype I] [DecidableEq I] (p : I → Parity) (b : ℕ)

/-- **The Laurent exponent of the class `ω_e`**: `-e_c - 1` for an even index `c`, and `1 - e_c` for an odd one. -/
def topExp (e : I → ℕ) (c : I) : ℤ :=
  match p c with
  | .even => -(e c : ℤ) - 1
  | .odd => 1 - (e c : ℤ)

/-- The sign for moving the variable `y_a` to its place in the Laurent monomial with the exponent `k`: the product of
`(-1)^{|a| k_c}` over the odd indices `c` before `a`. The exponents of the even variables do not contribute. -/
def topMoveSign (a : I) (k : I → ℤ) : K :=
  ∏ c, if Fintype.equivFin I c < Fintype.equivFin I a ∧ p c = .odd then Parity.koszulSign K (p a) (p c) ^ (k c).toNat
    else 1

/-- **The coefficient of `E_ab = y_a ∂/∂y_b` on the class `ω_e`.** For `a = b` it is the exponent of `y_a`. For
`a ≠ b` it is the product of the signs of `derVar b` and `mulVar a` with the Laurent exponents, and of the exponent of
`y_b` for an even `b`. -/
def topCoeff (x : I × I) (e : I → ℕ) : K :=
  if x.1 = x.2 then (topExp p e x.1 : K)
  else topMoveSign K p x.2 (topExp p e) * (match p x.2 with | .even => (topExp p e x.2 : K) | .odd => 1) *
    topMoveSign K p x.1 (fun c => topExp p e c - if c = x.2 then 1 else 0)

/-- **The action of `E_ab` on the classes `ω_e`**: `E_ab ω_e` is a multiple of `ω_{e'}`, `e' = e - ε_a + ε_b`, or zero
if `e'` is not an index of dual degree `b` (then `y_a ∂/∂y_b` maps the Laurent monomial to zero or into `𝒫`). -/
def topAct (x : I × I) (e : SymIndex p b) : SymIndex p b →₀ K :=
  haveI := Classical.propDecidable
  if h : (x.1 = x.2 ∨ 1 ≤ e.1 x.1) ∧
      IsSymIndex p b (fun c => e.1 c + (if c = x.2 then 1 else 0) - (if c = x.1 then 1 else 0)) then
    Finsupp.single ⟨_, h.2⟩ (topCoeff K p x e.1)
  else 0

/-- The number of the odd indices before `c` in the fixed order of `I`. -/
def oddPos (c : I) : ℕ :=
  (Finset.univ.filter fun d => p d = .odd ∧ Fintype.equivFin I d < Fintype.equivFin I c).card

/-- The set `S` of the odd indices `c` with `e_c = 1`. -/
def oddSupport (e : I → ℕ) : Finset I := Finset.univ.filter fun c => p c = .odd ∧ e c = 1

/-- **The sign `τ(e) = (-1)^{∑_{c ∈ S} (pos(c) + 1) - |S|(|S| - 1)/2}`** of the local duality. -/
def topSign (e : I → ℕ) : K :=
  (-1) ^ (∑ c ∈ oddSupport p e, (oddPos p c + 1) - (oddSupport p e).card * ((oddSupport p e).card - 1) / 2)

/-- **The local duality** `Φ(ω_e) = τ(e) e^*`, as a linear map from the classes to the dual basis of `Sym^b(V)`. -/
def topLocToHole : (SymIndex p b →₀ K) →ₗ[K] (SymIndex p b →₀ K) :=
  Finsupp.linearCombination K fun e => Finsupp.single e (topSign K p e.1)

/-! ### The matrix entries -/

/-- The odd indices before `a` in the fixed order of `I`. -/
private def oddBelow (a : I) : Finset I :=
  Finset.univ.filter fun c => p c = .odd ∧ Fintype.equivFin I c < Fintype.equivFin I a

omit [DecidableEq I] in
/-- The odd indices before `a`. -/
private theorem mem_oddBelow {a c : I} :
    c ∈ oddBelow p a ↔ p c = .odd ∧ Fintype.equivFin I c < Fintype.equivFin I a := by
  simp [oddBelow]

omit [DecidableEq I] in
/-- The number `pos(a)` counts the odd indices before `a`. -/
private theorem oddPos_eq (a : I) : oddPos p a = (oddBelow p a).card := rfl

omit [DecidableEq I] in
/-- An index is not before itself. -/
private theorem notMem_oddBelow_self (a : I) : a ∉ oddBelow p a := fun h => lt_irrefl _ ((mem_oddBelow p).mp h).2

omit [DecidableEq I] in
/-- An even index is not one of the odd indices before `a`. -/
private theorem notMem_oddBelow_of_even {a c : I} (hc : p c = .even) : c ∉ oddBelow p a := fun h => by
  rw [((mem_oddBelow p).mp h).1] at hc
  exact absurd hc (by decide)

/-- Of two different odd indices exactly one comes before the other. -/
private theorem ite_oddBelow_add {a d : I} (had : a ≠ d) (ha : p a = .odd) (hd : p d = .odd) :
    ((if a ∈ oddBelow p d then 1 else 0) + if d ∈ oddBelow p a then 1 else 0) = 1 := by
  have h1 : Fintype.equivFin I a ≠ Fintype.equivFin I d := fun h => had ((Fintype.equivFin I).injective h)
  rcases lt_or_gt_of_ne h1 with h | h
  · rw [ite_eq_left ((mem_oddBelow p).mpr ⟨ha, h⟩), ite_eq_right fun h' => lt_asymm h ((mem_oddBelow p).mp h').2]
  · rw [ite_eq_right fun h' => lt_asymm h ((mem_oddBelow p).mp h').2, ite_eq_left ((mem_oddBelow p).mpr ⟨hd, h⟩)]

/-- The sum of the exponents of the odd variables before `a` after a multiplication with `y_x`. -/
private theorem sum_oddBelow_add_single (a x : I) (m : I → ℕ) :
    ∑ c ∈ oddBelow p a, (m + Pi.single x 1 : I → ℕ) c =
      ∑ c ∈ oddBelow p a, m c + if x ∈ oddBelow p a then 1 else 0 := by
  simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single']

omit [DecidableEq I] in
/-- If the exponents of the odd variables are at most one, the numbers of the odd variables before `a` with the
exponents zero and one add up to the number of the odd indices before `a`. -/
private theorem sum_one_sub_add_sum (a : I) {m : I → ℕ} (hm : ∀ c, p c = .odd → m c ≤ 1) :
    ∑ c ∈ oddBelow p a, (1 - m c) + ∑ c ∈ oddBelow p a, m c = oddPos p a := by
  rw [← Finset.sum_add_distrib, oddPos_eq, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun c hc => ?_
  have := hm c ((mem_oddBelow p).mp hc).1
  omega

omit [CharZero K] [DecidableEq I] in
/-- The sign of `mulVar a` and `derVar a` for an odd index `a`: minus one to the number of the odd variables before
`a`, counted with their exponents. For an even index it is one. -/
private theorem moveSign_eq_ite (a : I) (m : I → ℕ) :
    moveSign K p a m = if p a = .odd then (-1) ^ ∑ c ∈ oddBelow p a, m c else 1 := by
  split_ifs with ha
  · rw [moveSign, ← Finset.prod_pow_eq_pow_sum, oddBelow, Finset.prod_filter]
    refine Finset.prod_congr rfl fun c _ => ?_
    by_cases h1 : Fintype.equivFin I c < Fintype.equivFin I a <;> cases h2 : p c <;> simp [h1, ha]
  · have ha' : p a = .even := by cases h : p a <;> simp_all
    exact Finset.prod_eq_one fun c _ => by simp [ha']

omit [CharZero K] [DecidableEq I] in
/-- The sign `topMoveSign` for an odd index `a`: minus one to the number of the odd variables before `a`, counted with
their Laurent exponents. For an even index it is one. -/
private theorem topMoveSign_eq_ite (a : I) (k : I → ℤ) :
    topMoveSign K p a k = if p a = .odd then (-1) ^ ∑ c ∈ oddBelow p a, (k c).toNat else 1 := by
  split_ifs with ha
  · rw [topMoveSign, ← Finset.prod_pow_eq_pow_sum, oddBelow, Finset.prod_filter]
    refine Finset.prod_congr rfl fun c _ => ?_
    by_cases h1 : Fintype.equivFin I c < Fintype.equivFin I a <;> cases h2 : p c <;> simp [h1, ha]
  · have ha' : p a = .even := by cases h : p a <;> simp_all
    exact Finset.prod_eq_one fun c _ => by simp [ha']

omit [Fintype I] [DecidableEq I] in
/-- The Laurent exponent of an odd variable. -/
private theorem topExp_of_odd {c : I} (hc : p c = .odd) (e : I → ℕ) : topExp p e c = 1 - (e c : ℤ) := by
  unfold topExp
  rw [hc]

omit [Fintype I] [DecidableEq I] in
/-- The Laurent exponent of an even variable. -/
private theorem topExp_of_even {c : I} (hc : p c = .even) (e : I → ℕ) : topExp p e c = -(e c : ℤ) - 1 := by
  unfold topExp
  rw [hc]

omit [CharZero K] in
/-- **The coefficient of `E_ab`, `a ≠ b`, on the class `ω_e`, `e = f + ε_a`.** The first factor counts the odd
variables before `b` with exponent zero in `e`, the last one the odd variables before `a` with exponent zero in
`f + ε_b`. -/
private theorem topCoeff_eq {a d : I} (had : a ≠ d) (f : I → ℕ) :
    topCoeff K p (a, d) (f + Pi.single a 1) =
      (if p d = .odd then (-1) ^ ∑ c ∈ oddBelow p d, (1 - (f + Pi.single a 1 : I → ℕ) c) else 1) *
        (if p d = .even then -((f d : K) + 1) else 1) *
          (if p a = .odd then (-1) ^ ∑ c ∈ oddBelow p a, (1 - (f + Pi.single d 1 : I → ℕ) c) else 1) := by
  rw [topCoeff, ite_eq_right had, topMoveSign_eq_ite, topMoveSign_eq_ite]
  dsimp only
  congr 1
  · congr 1
    · split_ifs
      · refine congrArg _ (Finset.sum_congr rfl fun c hc => ?_)
        rw [topExp_of_odd p ((mem_oddBelow p).mp hc).1]
        omega
      · rfl
    · cases hd : p d
      · rw [ite_eq_left rfl, topExp_of_even p hd, Pi.add_apply, Pi.single_eq_of_ne (Ne.symm had), add_zero]
        push_cast
        ring
      · rfl
  · split_ifs
    · refine congrArg _ (Finset.sum_congr rfl fun c hc => ?_)
      have hca : c ≠ a := fun h => notMem_oddBelow_self p a (h ▸ hc)
      rw [topExp_of_odd p ((mem_oddBelow p).mp hc).1, Pi.add_apply, Pi.add_apply, Pi.single_eq_of_ne hca, add_zero]
      by_cases hcd : c = d
      · rw [ite_eq_left hcd, hcd, Pi.single_eq_same]
        omega
      · rw [ite_eq_right hcd, Pi.single_eq_of_ne hcd]
        omega
    · rfl

/-- The parity of a monomial gives the sign `(-1)^{|S|}`. -/
private theorem koszulSign_sym_par (q : Parity) (e : SymIndex p b) :
    Parity.koszulSign K q ((sym K p b).par e) = if q = .odd then (-1) ^ (oddSupport p e.1).card else 1 := by
  split_ifs with hq
  · rw [hq, sym_par, weightParity]
    have h1 : (∑ i, if p i = .odd then (sym K p b).wt e i else 0) = ((oddSupport p e.1).card : ℤ) := by
      rw [oddSupport, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [sym_wt]
      by_cases h : p c = .odd
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (e.2.1 c h) with h' | h' <;> simp [h, h']
      · simp [h]
    rw [h1]
    split_ifs with h
    · rw [((Int.even_natCast _).mp h).neg_one_pow]
      rfl
    · rw [(Nat.not_even_iff_odd.mp fun h' => h ((Int.even_natCast _).mpr h')).neg_one_pow]
      rfl
  · have hq' : q = .even := by cases q <;> simp_all
    rw [hq', Parity.koszulSign_even_left]

/-- The parity of the class `ω_e` is the parity of the monomial `y^e`. -/
private theorem topPar_eq (e : SymIndex p b) :
    (if Even (oddCount p) then Parity.even else .odd) + weightParity p (topExp p e.1) = (sym K p b).par e := by
  rw [sym_par, weightParity, weightParity]
  have h1 : (∑ i, if p i = .odd then (sym K p b).wt e i else 0) =
      ∑ c ∈ Finset.univ.filter (fun c => p c = .odd), (e.1 c : ℤ) := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun c _ => by rw [sym_wt]
  have h2 : (∑ i, if p i = .odd then topExp p e.1 i else 0) =
      (oddCount p : ℤ) - ∑ c ∈ Finset.univ.filter (fun c => p c = .odd), (e.1 c : ℤ) := by
    rw [oddCount, Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs with h
    · rw [topExp_of_odd p h]
      push_cast
      ring
    · rfl
  rw [h1, h2]
  generalize (∑ c ∈ Finset.univ.filter (fun c => p c = .odd), (e.1 c : ℤ)) = n
  by_cases hL : Even (oddCount p) <;> by_cases hn : Even n
  · rw [ite_eq_left hL, ite_eq_left hn, ite_eq_left (Int.even_sub.mpr (iff_of_true (Int.even_natCast _ |>.mpr hL) hn))]
    rfl
  · rw [ite_eq_left hL, ite_eq_right hn,
      ite_eq_right fun h => hn ((Int.even_sub.mp h).mp ((Int.even_natCast _).mpr hL))]
    rfl
  · rw [ite_eq_right hL, ite_eq_left hn,
      ite_eq_right fun h => hL ((Int.even_natCast _).mp ((Int.even_sub.mp h).mpr hn))]
    rfl
  · rw [ite_eq_right hL, ite_eq_right hn, ite_eq_left (Int.even_sub.mpr (iff_of_false
      (fun h => hL ((Int.even_natCast _).mp h)) hn))]
    rfl

/-- The exponent of the sign `τ` for a set `S` of odd indices. -/
private def topSignExp (S : Finset I) : ℕ := ∑ c ∈ S, (oddPos p c + 1) - S.card * (S.card - 1) / 2

omit [CharZero K] [DecidableEq I] in
/-- The sign `τ(e)` as a power of `-1`. -/
private theorem topSign_eq (e : I → ℕ) : topSign K p e = (-1) ^ topSignExp p (oddSupport p e) := rfl

/-- The numbers `pos(c) + 1` of the elements of a set of odd indices are different, so their sum is at least
`1 + 2 + ⋯ + |S|`. -/
private theorem le_sum_oddPos {S : Finset I} (hS : ∀ c ∈ S, p c = .odd) :
    S.card * (S.card + 1) / 2 ≤ ∑ c ∈ S, (oddPos p c + 1) := by
  induction S using Finset.induction_on_max_value (fun c => Fintype.equivFin I c) with
  | empty => simp
  | insert a S haS hmax ih =>
    rw [Finset.sum_insert haS, Finset.card_insert_of_notMem haS]
    have h1 := ih fun c hc => hS c (Finset.mem_insert_of_mem hc)
    -- all elements of `S` are odd indices before `a`
    have h2 : S.card ≤ oddPos p a := by
      rw [oddPos_eq]
      refine Finset.card_le_card fun c hc => (mem_oddBelow p).mpr ⟨hS c (Finset.mem_insert_of_mem hc), ?_⟩
      exact lt_of_le_of_ne (hmax c hc) fun h => haS ((Fintype.equivFin I).injective h ▸ hc)
    have h3 : (S.card + 1) * (S.card + 1 + 1) / 2 = S.card * (S.card + 1) / 2 + (S.card + 1) := by
      rw [show (S.card + 1) * (S.card + 1 + 1) = S.card * (S.card + 1) + (S.card + 1) * 2 by ring,
        Nat.add_mul_div_right _ _ two_pos]
    omega

/-- **The sign `τ` after adding an odd index `a` to `S`**: the exponent changes by `pos(a) + 1 - |S|`. -/
private theorem topSignExp_insert {S : Finset I} (hS : ∀ c ∈ S, p c = .odd) {a : I} (haS : a ∉ S) :
    topSignExp p (insert a S) + S.card = topSignExp p S + oddPos p a + 1 := by
  have h1 := le_sum_oddPos p hS
  rw [topSignExp, topSignExp, Finset.sum_insert haS, Finset.card_insert_of_notMem haS, Nat.add_sub_cancel]
  have h2 : (S.card + 1) * S.card / 2 = S.card * (S.card - 1) / 2 + S.card := by
    rcases Nat.eq_zero_or_pos S.card with h | h
    · simp [h]
    · obtain ⟨n, hn⟩ : ∃ n, S.card = n + 1 := ⟨S.card - 1, by omega⟩
      rw [hn, Nat.add_sub_cancel, show (n + 1 + 1) * (n + 1) = (n + 1) * n + (n + 1) * 2 by ring,
        Nat.add_mul_div_right _ _ two_pos]
  have h3 : S.card * (S.card + 1) / 2 = S.card * (S.card - 1) / 2 + S.card := by rw [mul_comm]; exact h2
  omega

omit [DecidableEq I] in
/-- The elements of `S` are odd. -/
private theorem odd_of_mem_oddSupport {e : I → ℕ} {c : I} (hc : c ∈ oddSupport p e) : p c = .odd :=
  (Finset.mem_filter.mp hc).2.1

/-- Multiplying with an odd variable that does not occur adds it to `S`. -/
private theorem oddSupport_add_odd {f : I → ℕ} {a : I} (ha : p a = .odd) (hf : f a = 0) :
    oddSupport p (f + Pi.single a 1) = insert a (oddSupport p f) := by
  ext c
  simp only [oddSupport, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Pi.add_apply,
    Pi.single_apply]
  by_cases h : c = a
  · subst h
    simp [ha, hf]
  · simp [h]

/-- Multiplying with an even variable does not change `S`. -/
private theorem oddSupport_add_even {f : I → ℕ} {a : I} (ha : p a = .even) :
    oddSupport p (f + Pi.single a 1) = oddSupport p f := by
  ext c
  simp only [oddSupport, Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Pi.single_apply]
  by_cases h : c = a
  · subst h
    simp [ha]
  · simp [h]

omit [DecidableEq I] in
/-- An odd variable with exponent zero is not in `S`. -/
private theorem notMem_oddSupport {f : I → ℕ} {a : I} (hf : f a = 0) : a ∉ oddSupport p f := fun h => by
  rw [(Finset.mem_filter.mp h).2.2] at hf
  exact absurd hf one_ne_zero

/-! ### The matrix entries of the three representations -/

omit [CharZero K] in
/-- The matrix units of `Sym^b(V)` on the monomial `y^{f + ε_b}`: the coefficient of `y^{f + ε_a}` in `E_ab y^{f+ε_b}`
is the product of the signs and coefficients of `derVar b` and `mulVar a`. -/
private theorem symOp_add_single {a d : I} (had : a ≠ d) (f : I → ℕ) :
    symOp K p (a, d) (Finsupp.single (f + Pi.single d 1) 1) (f + Pi.single a 1) =
      moveSign K p d f * downCoeff K (p d) (f d + 1) * (moveSign K p a f * upCoeff K (p a) (f a)) := by
  have h1 : f + Pi.single d 1 - Pi.single d 1 = f := funext fun c => by simp
  rw [symOp_single, h1, Finsupp.single_eq_same, one_mul, moveSign_add_self]
  simp [had]

/-- The coefficient of `E_ab`, `a ≠ b`, of `Sym^b(V)` from `y^{f+ε_b}` to `y^{f+ε_a}`. -/
private theorem sym_act_eq {a d : I} (had : a ≠ d) {f : I → ℕ} {e e' : SymIndex p b} (he : e.1 = f + Pi.single a 1)
    (he' : e'.1 = f + Pi.single d 1) : (sym K p b).act (a, d) e' e =
      moveSign K p d f * downCoeff K (p d) (f d + 1) * (moveSign K p a f * upCoeff K (p a) (f a)) := by
  change symOp K p (a, d) (Finsupp.single e'.1 1) e.1 = _
  rw [he, he']
  exact symOp_add_single K p had f

/-- The matrix entries of `E_ab`, `a ≠ b`, on the dual `holeRep K p b`. -/
private theorem holeRep_act_of_ne {a d : I} (had : a ≠ d) (e e' : SymIndex p b) :
    (holeRep K p b).act (a, d) e e' =
      -Parity.koszulSign K (p a + p d) ((sym K p b).par e) * (sym K p b).act (a, d) e' e := by
  rw [addStr_act, Finsupp.add_apply, Finsupp.smul_apply, strace, ite_eq_right had, mul_zero, zero_smul, add_zero]
  rfl

/-- The matrix entries of `E_ab`, `a ≠ b`, on `Sym^b(V^*) ⊗ (-str)`. -/
private theorem twist_act_of_ne {a d : I} (had : a ≠ d) (e e' : SymIndex p b) :
    ((sym K p b).twist.addStr (-1)).act (a, d) e e' =
      -Parity.koszulSign K (p a) (p a + p d) * (sym K p b).act (d, a) e e' := by
  rw [addStr_act, Finsupp.add_apply, Finsupp.smul_apply, strace, ite_eq_right had, mul_zero, zero_smul, add_zero]
  change (-Parity.koszulSign K (p a) (p a + p d) • (sym K p b).act (d, a) e) e' = _
  rw [Finsupp.smul_apply, smul_eq_mul]

omit [CharZero K] in
/-- The matrix entries of the classes `ω_e` for the pairs `e = f + ε_a`, `e' = f + ε_b`. -/
private theorem topAct_apply_of {a d : I} {f : I → ℕ} {e e' : SymIndex p b}
    (he : e.1 = f + Pi.single a 1) (he' : e'.1 = f + Pi.single d 1) :
    topAct K p b (a, d) e e' = topCoeff K p (a, d) e.1 := by
  unfold topAct
  dsimp only
  split_ifs with h
  · rw [Finsupp.single_apply, ite_eq_left]
    · -- the coefficient is the same for every choice of the decidability of equality
      exact congrArg (fun inst => @topCoeff K _ I _ inst p (a, d) e.1) (Subsingleton.elim _ _)
    · refine Subtype.ext (funext fun c => ?_)
      dsimp only
      rw [he, he', Pi.add_apply, Pi.add_apply, Pi.single_apply, Pi.single_apply]
      split_ifs <;> omega
  · refine absurd ⟨Or.inr ?_, ?_⟩ h
    · rw [he, Pi.add_apply, Pi.single_eq_same]
      omega
    · convert e'.2 using 1
      funext c
      rw [he, he', Pi.add_apply, Pi.add_apply, Pi.single_apply, Pi.single_apply]
      split_ifs <;> omega

omit [CharZero K] in
/-- The matrix entries of the classes `ω_e` vanish for the other pairs. -/
private theorem topAct_apply_eq_zero {a d : I} (had : a ≠ d) {e e' : SymIndex p b}
    (H : ¬∃ f : I → ℕ, e.1 = f + Pi.single a 1 ∧ e'.1 = f + Pi.single d 1) :
    topAct K p b (a, d) e e' = 0 := by
  unfold topAct
  dsimp only
  split_ifs with h
  · rw [Finsupp.single_apply, ite_eq_right]
    intro h'
    have ha : e.1 a ≠ 0 := by
      rcases h.1 with h1 | h1
      · exact absurd h1 had
      · omega
    refine H ⟨e.1 - Pi.single a 1, (sub_add_single ha).symm, ?_⟩
    rw [← h']
    funext c
    dsimp only
    rw [Pi.add_apply, Pi.sub_apply, Pi.single_apply, Pi.single_apply]
    split_ifs <;> subst_vars <;> omega
  · rfl

omit [CharZero K] [DecidableEq I] in
/-- The diagonal matrix units multiply the class `ω_e` by its Laurent exponent. -/
theorem topAct_diag (i : I) (e : SymIndex p b) :
    topAct K p b (i, i) e = Finsupp.single e (topExp p e.1 i : K) := by
  unfold topAct
  dsimp only
  split_ifs with h
  · congr 1
    · refine Subtype.ext (funext fun c => ?_)
      dsimp only
      split_ifs <;> omega
    · rw [topCoeff, ite_eq_left rfl]
  · refine absurd ⟨Or.inl rfl, ?_⟩ h
    convert e.2 using 1
    funext c
    split_ifs <;> omega

/-- The weights of `holeRep K p b` are the Laurent exponents of the classes. -/
private theorem holeRep_wt (e : SymIndex p b) (i : I) : (holeRep K p b).wt e i = topExp p e.1 i := by
  change -(sym K p b).wt e i + (-1 : ℤ) * sgn ℤ (p i) = _
  rw [sym_wt]
  cases h : p i
  · rw [topExp_of_even p h, sgn_even]
    ring
  · rw [topExp_of_odd p h, sgn_odd]
    ring

/-- The weights of `Sym^b(V^*) ⊗ (-str)` are the Laurent exponents of the classes. -/
private theorem twist_wt (e : SymIndex p b) (i : I) :
    ((sym K p b).twist.addStr (-1)).wt e i = topExp p e.1 i := by
  change -(sym K p b).wt e i + (-1 : ℤ) * sgn ℤ (p i) = _
  rw [sym_wt]
  cases h : p i
  · rw [topExp_of_even p h, sgn_even]
    ring
  · rw [topExp_of_odd p h, sgn_odd]
    ring

omit [CharZero K] in
/-- Two powers of `-1` are equal if the exponents have the same parity. -/
private theorem neg_one_pow_congr {m n : ℕ} (h : m % 2 = n % 2) : (-1 : K) ^ m = (-1) ^ n := by
  rw [neg_one_pow_eq_pow_mod_two, h, ← neg_one_pow_eq_pow_mod_two]

omit [CharZero K] [DecidableEq I] in
/-- The sign `τ(e)` is not zero. -/
theorem topSign_ne_zero (e : I → ℕ) : topSign K p e ≠ 0 :=
  pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)

/-! ### Local duality -/

/-- **The identity of the local duality** for the matrix entries: `τ(e') ⟨ω_{e'}, E ω_e⟩ = τ(e) ⟨e'^*, E e^*⟩`. -/
theorem topSign_mul_topAct (x : I × I) (e e' : SymIndex p b) :
    topSign K p e'.1 * topAct K p b x e e' = topSign K p e.1 * (holeRep K p b).act x e e' := by
  obtain ⟨a, d⟩ := x
  by_cases had : a = d
  · subst had
    rw [topAct_diag, (holeRep K p b).act_diag, holeRep_wt, Finsupp.single_apply]
    split_ifs with h
    · rw [h]
    · rw [mul_zero, mul_zero]
  rw [holeRep_act_of_ne K p b had]
  by_cases H : ∃ f : I → ℕ, e.1 = f + Pi.single a 1 ∧ e'.1 = f + Pi.single d 1
  swap
  · -- both sides vanish
    have h0 : (sym K p b).act (a, d) e' e = 0 := by
      by_contra h0
      obtain ⟨h1, h2, -⟩ := of_sym_act_ne_zero h0
      exact H ⟨e'.1 - Pi.single d 1, h1, (sub_add_single h2).symm⟩
    rw [topAct_apply_eq_zero K p b had H, h0, mul_zero, mul_zero, mul_zero]
  obtain ⟨f, he, he'⟩ := H
  have hfe : ∀ c, p c = .odd → (f + Pi.single a 1 : I → ℕ) c ≤ 1 := he ▸ e.2.1
  have hfe' : ∀ c, p c = .odd → (f + Pi.single d 1 : I → ℕ) c ≤ 1 := he' ▸ e'.2.1
  have hfa : p a = .odd → f a = 0 := fun ha => by
    have := hfe a ha
    rw [Pi.add_apply, Pi.single_eq_same] at this
    omega
  have hfd : p d = .odd → f d = 0 := fun hd => by
    have := hfe' d hd
    rw [Pi.add_apply, Pi.single_eq_same] at this
    omega
  have hT : ∀ c ∈ oddSupport p f, p c = .odd := fun c hc => odd_of_mem_oddSupport p hc
  -- the numbers of the odd variables before `a` and `d`
  have hZa := sum_one_sub_add_sum p a hfe'
  have hZd := sum_one_sub_add_sum p d hfe
  rw [sum_oddBelow_add_single] at hZa hZd
  rw [topAct_apply_of K p b he he', sym_act_eq K p b had he he', koszulSign_sym_par, topSign_eq, topSign_eq,
    he, he', topCoeff_eq K p had, moveSign_eq_ite, moveSign_eq_ite]
  generalize ∑ c ∈ oddBelow p a, (1 - (f + Pi.single d 1 : I → ℕ) c) = Za at hZa ⊢
  generalize ∑ c ∈ oddBelow p d, (1 - (f + Pi.single a 1 : I → ℕ) c) = Zd at hZd ⊢
  generalize ∑ c ∈ oddBelow p a, f c = Oa at hZa ⊢
  generalize ∑ c ∈ oddBelow p d, f c = Od at hZd ⊢
  cases ha : p a <;> cases hd : p d
  · -- `a`, `d` even
    rw [oddSupport_add_even p ha, oddSupport_add_even p hd]
    simp only [reduceCtorEq, ite_false, ite_true, Parity.even_add, upCoeff, downCoeff]
    push_cast
    ring
  · -- `a` even, `d` odd
    have hd0 := hfd hd
    rw [oddSupport_add_even p ha, oddSupport_add_odd p hd hd0]
    have h1 := topSignExp_insert p hT (notMem_oddSupport p hd0)
    rw [ite_eq_right (notMem_oddBelow_of_even p ha)] at hZd
    simp only [reduceCtorEq, ite_false, ite_true, Parity.even_add, upCoeff, downCoeff, hd0, zero_add, Nat.not_even_one]
    have key : (-1 : K) ^ (topSignExp p (insert d (oddSupport p f)) + Zd) =
        (-1) ^ (topSignExp p (oddSupport p f) + (oddSupport p f).card + 1 + Od) :=
      neg_one_pow_congr K (by omega)
    linear_combination key
  · -- `a` odd, `d` even
    have ha0 := hfa ha
    rw [oddSupport_add_odd p ha ha0, oddSupport_add_even p hd, Finset.card_insert_of_notMem (notMem_oddSupport p ha0)]
    have h1 := topSignExp_insert p hT (notMem_oddSupport p ha0)
    rw [ite_eq_right (notMem_oddBelow_of_even p hd)] at hZa
    simp only [reduceCtorEq, ite_false, ite_true, Parity.add_even, upCoeff, downCoeff, ha0, Even.zero]
    have key : (-1 : K) ^ (topSignExp p (oddSupport p f) + Za) =
        (-1) ^ (topSignExp p (insert a (oddSupport p f)) + ((oddSupport p f).card + 1) + Oa) :=
      neg_one_pow_congr K (by omega)
    push_cast
    linear_combination (-(f d : K) - 1) * key
  · -- `a`, `d` odd
    have ha0 := hfa ha
    have hd0 := hfd hd
    rw [oddSupport_add_odd p ha ha0, oddSupport_add_odd p hd hd0]
    have h1 := topSignExp_insert p hT (notMem_oddSupport p ha0)
    have h2 := topSignExp_insert p hT (notMem_oddSupport p hd0)
    have h3 := ite_oddBelow_add p had ha hd
    simp only [reduceCtorEq, ite_false, ite_true, Parity.odd_add_odd, upCoeff, downCoeff, ha0, hd0, Even.zero,
      zero_add, Nat.not_even_one]
    generalize (if a ∈ oddBelow p d then 1 else 0) = s₁ at hZd h3
    generalize (if d ∈ oddBelow p a then 1 else 0) = s₂ at hZa h3
    have key : (-1 : K) ^ (topSignExp p (insert d (oddSupport p f)) + Zd + Za) =
        (-1) ^ (topSignExp p (insert a (oddSupport p f)) + 1 + Od + Oa) :=
      neg_one_pow_congr K (by omega)
    linear_combination key

/-- **The classes `ω_e` of dual degree `b` of the top local cohomology** as a representation of `𝔤𝔩(M|L)`. It is given
by its matrix entries `topAct`, the coefficients of `E_ab = y_a ∂/∂y_b` on the classes `ω_e` (`topCoeff`); its
commutation relations are those of `holeRep`, transported by the diagonal map `Φ` (`act_lin_of_diag`). The weight of
`ω_e` is its Laurent exponent, and its parity is the parity `|e|` of the monomial `y^e`. -/
def topLocRep : GlRep K p (SymIndex p b) :=
  ofWeights (if Even (oddCount p) then .even else .odd) (topAct K p b) (fun e => topExp p e.1)
    (act_lin_of_diag (holeRep K p b) (s := fun e => topSign K p e.1) (fun e => topSign_ne_zero K p e.1)
      fun x e e' => topSign_mul_topAct K p b x e e')
    fun i e => topAct_diag K p b i e

/-- The parity of the class `ω_e` is the parity of the monomial `y^e`. -/
private theorem topLocRep_par (e : SymIndex p b) : (topLocRep K p b).par e = (sym K p b).par e :=
  topPar_eq K p b e

/-- **Local duality with signs**: `Φ` is a homomorphism of representations from the classes `ω_e` to
`holeRep K p b = Sym^b(V)^* ⊗ (-str)`; it commutes with all matrix units `E_ab` and preserves the parities. -/
theorem isHom_topLocRep_holeRep : (topLocRep K p b).IsHom (holeRep K p b) (topLocToHole K p b) :=
  isHom_diagMap (fun x e e' => topSign_mul_topAct K p b x e e') fun e => topLocRep_par K p b e

omit [CharZero K] [DecidableEq I] in
/-- The local duality `Φ` is bijective. -/
theorem topLocToHole_bijective : Function.Bijective (topLocToHole K p b) :=
  bijective_diagMap fun e => topSign_ne_zero K p e.1

/-- **The local duality is an equivalence** of the representations `topLocRep K p b` and `holeRep K p b`. -/
theorem equivalent_topLocRep_holeRep : (topLocRep K p b).Equivalent (holeRep K p b) :=
  ⟨LinearEquiv.ofBijective _ (topLocToHole_bijective K p b), isHom_topLocRep_holeRep K p b⟩

/-- The coefficient `∏_{c ∈ S} (-1)^{pos(c)+1} / e!` of the local duality in the dual letters, where
`e! = ∏_{c even} e_c!`. -/
def dualLetterCoeff (e : I → ℕ) : K :=
  (∏ c ∈ oddSupport p e, (-1 : K) ^ (oddPos p c + 1)) / ∏ c, if p c = .even then ((e c).factorial : K) else 1

/-! ### Local duality in the dual letters -/

/-- The product `e! = ∏_{c even} e_c!` of the factorials of the exponents of the even variables. -/
private def evenFact (m : I → ℕ) : K := ∏ c, if p c = .even then ((m c).factorial : K) else 1

omit [CharZero K] in
/-- A multiplication with an even variable `y_x` multiplies `e!` by `e_x + 1`. -/
private theorem evenFact_add_single (m : I → ℕ) (x : I) :
    evenFact K p (m + Pi.single x 1) = evenFact K p m * (if p x = .even then (m x : K) + 1 else 1) := by
  have h : ∀ c, (if p c = .even then (((m + Pi.single x 1 : I → ℕ) c).factorial : K) else 1) =
      (if p c = .even then ((m c).factorial : K) else 1) *
        (if c = x then (if p x = .even then (m x : K) + 1 else 1) else 1) := by
    intro c
    by_cases hc : c = x
    · subst hc
      rw [Pi.add_apply, Pi.single_eq_same, ite_eq_left rfl]
      split_ifs
      · rw [Nat.factorial_succ]
        push_cast
        ring
      · ring
    · rw [Pi.add_apply, Pi.single_eq_of_ne hc, add_zero, ite_eq_right hc, mul_one]
  rw [evenFact, evenFact, Finset.prod_congr rfl fun c _ => h c, Finset.prod_mul_distrib, Finset.prod_ite_eq',
    ite_eq_left (Finset.mem_univ x)]

omit [DecidableEq I] in
/-- The product of the factorials is not zero. -/
private theorem evenFact_ne_zero (m : I → ℕ) : evenFact K p m ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun c _ => by
    split_ifs
    · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    · exact one_ne_zero

omit [DecidableEq I] in
/-- The coefficient of the local duality in the dual letters is not zero. -/
private theorem dualLetterCoeff_ne_zero (e : I → ℕ) : dualLetterCoeff K p e ≠ 0 :=
  div_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (evenFact_ne_zero K p e)

omit [CharZero K] [DecidableEq I] in
/-- The coefficient of `Ξ` as a power of `-1` divided by `e!`. -/
private theorem dualLetterCoeff_eq (e : I → ℕ) :
    dualLetterCoeff K p e = (-1) ^ (∑ c ∈ oddSupport p e, (oddPos p c + 1)) / evenFact K p e := by
  rw [dualLetterCoeff, Finset.prod_pow_eq_pow_sum]
  rfl

/-- **The identity of the local duality in the dual letters** for the matrix entries. -/
private theorem dualLetterCoeff_mul_topAct (x : I × I) (e e' : SymIndex p b) :
    dualLetterCoeff K p e'.1 * topAct K p b x e e' =
      dualLetterCoeff K p e.1 * ((sym K p b).twist.addStr (-1)).act x e e' := by
  obtain ⟨a, d⟩ := x
  by_cases had : a = d
  · subst had
    rw [topAct_diag, ((sym K p b).twist.addStr (-1)).act_diag, twist_wt, Finsupp.single_apply]
    split_ifs with h
    · rw [h]
    · rw [mul_zero, mul_zero]
  rw [twist_act_of_ne K p b had]
  by_cases H : ∃ f : I → ℕ, e.1 = f + Pi.single a 1 ∧ e'.1 = f + Pi.single d 1
  swap
  · -- both sides vanish
    have h0 : (sym K p b).act (d, a) e e' = 0 := by
      by_contra h0
      obtain ⟨h1, h2, -⟩ := of_sym_act_ne_zero h0
      exact H ⟨e.1 - Pi.single a 1, (sub_add_single h2).symm, h1⟩
    rw [topAct_apply_eq_zero K p b had H, h0, mul_zero, mul_zero, mul_zero]
  obtain ⟨f, he, he'⟩ := H
  have hfe : ∀ c, p c = .odd → (f + Pi.single a 1 : I → ℕ) c ≤ 1 := he ▸ e.2.1
  have hfe' : ∀ c, p c = .odd → (f + Pi.single d 1 : I → ℕ) c ≤ 1 := he' ▸ e'.2.1
  have hfa : p a = .odd → f a = 0 := fun ha => by
    have := hfe a ha
    rw [Pi.add_apply, Pi.single_eq_same] at this
    omega
  have hfd : p d = .odd → f d = 0 := fun hd => by
    have := hfe' d hd
    rw [Pi.add_apply, Pi.single_eq_same] at this
    omega
  have hZa := sum_one_sub_add_sum p a hfe'
  have hZd := sum_one_sub_add_sum p d hfe
  rw [sum_oddBelow_add_single] at hZa hZd
  rw [topAct_apply_of K p b he he', sym_act_eq K p b (Ne.symm had) he' he, dualLetterCoeff_eq,
    dualLetterCoeff_eq, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff (evenFact_ne_zero K p _)
    (evenFact_ne_zero K p _), he, he', topCoeff_eq K p had, moveSign_eq_ite, moveSign_eq_ite,
    evenFact_add_single, evenFact_add_single]
  generalize ∑ c ∈ oddBelow p a, (1 - (f + Pi.single d 1 : I → ℕ) c) = Za at hZa ⊢
  generalize ∑ c ∈ oddBelow p d, (1 - (f + Pi.single a 1 : I → ℕ) c) = Zd at hZd ⊢
  generalize ∑ c ∈ oddBelow p a, f c = Oa at hZa ⊢
  generalize ∑ c ∈ oddBelow p d, f c = Od at hZd ⊢
  generalize evenFact K p f = F
  cases ha : p a <;> cases hd : p d
  · -- `a`, `d` even
    rw [oddSupport_add_even p ha, oddSupport_add_even p hd]
    simp only [reduceCtorEq, ite_false, ite_true, upCoeff, downCoeff, Parity.koszulSign_even_left]
    push_cast
    ring
  · -- `a` even, `d` odd
    have hd0 := hfd hd
    rw [oddSupport_add_even p ha, oddSupport_add_odd p hd hd0, Finset.sum_insert (notMem_oddSupport p hd0)]
    rw [ite_eq_right (notMem_oddBelow_of_even p ha)] at hZd
    simp only [reduceCtorEq, ite_false, ite_true, upCoeff, downCoeff, hd0, Even.zero, Parity.koszulSign_even_left]
    have key : (-1 : K) ^ (oddPos p d + 1 + ∑ c ∈ oddSupport p f, (oddPos p c + 1) + Zd) =
        (-1) ^ (∑ c ∈ oddSupport p f, (oddPos p c + 1) + Od + 1) :=
      neg_one_pow_congr K (by omega)
    push_cast
    linear_combination ((f a : K) + 1) * F * key
  · -- `a` odd, `d` even
    have ha0 := hfa ha
    rw [oddSupport_add_odd p ha ha0, oddSupport_add_even p hd, Finset.sum_insert (notMem_oddSupport p ha0)]
    rw [ite_eq_right (notMem_oddBelow_of_even p hd)] at hZa
    simp only [reduceCtorEq, ite_false, ite_true, upCoeff, downCoeff, ha0, zero_add, Nat.not_even_one,
      Parity.add_even, Parity.koszulSign_odd_odd]
    have key : (-1 : K) ^ (∑ c ∈ oddSupport p f, (oddPos p c + 1) + Za + 1) =
        (-1) ^ (oddPos p a + 1 + ∑ c ∈ oddSupport p f, (oddPos p c + 1) + Oa) :=
      neg_one_pow_congr K (by omega)
    linear_combination ((f d : K) + 1) * F * key
  · -- `a`, `d` odd
    have ha0 := hfa ha
    have hd0 := hfd hd
    rw [oddSupport_add_odd p ha ha0, oddSupport_add_odd p hd hd0, Finset.sum_insert (notMem_oddSupport p ha0),
      Finset.sum_insert (notMem_oddSupport p hd0)]
    have h3 := ite_oddBelow_add p had ha hd
    simp only [reduceCtorEq, ite_false, ite_true, upCoeff, downCoeff, ha0, hd0, zero_add, Even.zero,
      Nat.not_even_one, Parity.odd_add_odd, Parity.koszulSign_even_right]
    generalize (if a ∈ oddBelow p d then 1 else 0) = s₁ at hZd h3
    generalize (if d ∈ oddBelow p a then 1 else 0) = s₂ at hZa h3
    have key : (-1 : K) ^ (oddPos p d + 1 + ∑ c ∈ oddSupport p f, (oddPos p c + 1) + Zd + Za) =
        (-1) ^ (oddPos p a + 1 + ∑ c ∈ oddSupport p f, (oddPos p c + 1) + 1 + Oa + Od) :=
      neg_one_pow_congr K (by omega)
    linear_combination F * key

/-- **Local duality in the dual letters**: `Ξ(ω_e) = ∏_{c ∈ S} (-1)^{pos(c)+1} x^e/e!` is an isomorphism of
representations from the classes `ω_e` to `Sym^b(V^*) ⊗ (-str)`, where `Sym^b(V^*)` is the twist of `Sym^b(V)` by minus
the supertranspose (the letters `x_c` with `E_ab x_c = -(-1)^{(|a|+|b|)|c|} δ_ac x_b`). -/
theorem exists_dualLettersEquiv : ∃ f : (SymIndex p b →₀ K) ≃ₗ[K] (SymIndex p b →₀ K),
    (topLocRep K p b).IsHom (letI := Fintype.ofFinite (SymIndex p b); ((sym K p b).twist).addStr (-1)) f ∧
      ∀ e, f (Finsupp.single e 1) = Finsupp.single e (dualLetterCoeff K p e.1) := by
  refine ⟨LinearEquiv.ofBijective _ (bijective_diagMap fun e => dualLetterCoeff_ne_zero K p e.1),
    isHom_diagMap (fun x e e' => dualLetterCoeff_mul_topAct K p b x e e') fun e => topLocRep_par K p b e,
    fun e => ?_⟩
  rw [LinearEquiv.ofBijective_apply, Finsupp.linearCombination_single, one_smul]

end VertexAlgebraTools.GlRep
