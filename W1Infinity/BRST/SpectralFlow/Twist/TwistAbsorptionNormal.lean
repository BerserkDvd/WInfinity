module

public import W1Infinity.BRST.SpectralFlow.Twist.TwistAbsorptionIndex

/-!
# A basis of monomials of `ρ ⊗ F`

Let `F` be the algebra of the polynomials in the supercommuting letters `t_s`, `x_a`, `y_a`, `P` a set of letters with
negative modes, and `F_P` the polynomials in the letters of `P` (`letterSpan`). For a linear order of the letters in
which the creation operators come first, this file gives a basis of `ρ ⊗ F_P` by monomials.

* `MonoIndex P`: the normal words (`NormalWord`) all of whose letters belong to `P`. `monoOf` is the normal word of a
  list of letters of `P` without repeated odd letters: its letters in increasing order.
* `word_eq_zero_or_smul`: **a monomial is zero, or a sign times the normal word of its letters.** If it is not zero,
  its odd letters are not repeated.
* `perm_of_monoOf_eq`, `monoOf_monoIndex`: two lists have the same normal word if and only if they are permutations
  of each other, and every normal word is the normal word of its letters.
* `linearIndependent_monoVec`, `span_monoVec`: **the vectors `monoVec (j, w) = m_j ⊗ w` form a basis of `ρ ⊗ F_P`.**
* `modeEnergy_monoVec`, `lineCharge_monoVec`: the vectors of the basis are eigenvectors of the energy `modeEnergy` and
  of the charge `lineCharge`.
* `absTensorLT_le_span_monoVec`: for the letters `biModes` of the table, the elements of rank smaller than `R`
  (`absTensorLT`) are combinations of the vectors of the basis of rank smaller than `R`.

*Proofs.* The letters supercommute, so a monomial is a sign times the monomial of the same letters in another order,
and the square of an odd letter is zero. The normal words of the letters with negative modes form a basis of `F`
(`LinearOPE.basis`), and the products of the basis vectors of `ρ` with them a basis of `ρ ⊗ F`. A monomial is an
eigenvector of the degree operators, and a diagonal matrix unit `E_aa` multiplies it by the number of its letters `y_a`
minus the number of its letters `x_a`.
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open scoped TensorProduct

variable {K : Type u} [Field K] [Algebra ℚ K] {I J : Type} [DecidableEq I] {n : ℕ} {p : I → Parity}

/-! ### The letters as letters of the mode algebra -/

/-- The letter `a₍ₘ₎` of `F` as a letter of the mode algebra. -/
abbrev monoLetter (z : (Fin n ⊕ (I ⊕ I)) × ℤ) : Letter (Fin n ⊕ (I ⊕ I)) := LinearOPE.letter z.1 z.2

/-- A letter of the mode algebra as a letter `a₍ₘ₎` of `F`. -/
abbrev monoPair (x : Letter (Fin n ⊕ (I ⊕ I))) : (Fin n ⊕ (I ⊕ I)) × ℤ := ((ofLex x).2, (ofLex x).1)

omit [DecidableEq I] in
/-- The two descriptions of the letters are inverse to each other. -/
theorem monoPair_monoLetter (z : (Fin n ⊕ (I ⊕ I)) × ℤ) : monoPair (monoLetter z) = z := rfl

omit [DecidableEq I] in
/-- The two descriptions of the letters are inverse to each other. -/
theorem monoLetter_monoPair (x : Letter (Fin n ⊕ (I ⊕ I))) : monoLetter (monoPair x) = x := rfl

omit [DecidableEq I] in
/-- Different letters of `F` are different letters of the mode algebra. -/
theorem monoLetter_injective : Function.Injective (monoLetter (I := I) (n := n)) := fun z z' h => by
  rw [← monoPair_monoLetter z, h, monoPair_monoLetter]

omit [DecidableEq I] in
/-- The letters of a list of letters of `F`, as letters of the mode algebra and back. -/
theorem map_monoPair_map_monoLetter : ∀ L : List ((Fin n ⊕ (I ⊕ I)) × ℤ), (L.map monoLetter).map monoPair = L
  | [] => rfl
  | z :: L => by rw [List.map_cons, List.map_cons, map_monoPair_map_monoLetter L]; rfl

omit [DecidableEq I] in
/-- The letters of a list of letters of the mode algebra, as letters of `F` and back. -/
theorem map_monoLetter_map_monoPair : ∀ w : List (Letter (Fin n ⊕ (I ⊕ I))), (w.map monoPair).map monoLetter = w
  | [] => rfl
  | x :: w => by rw [List.map_cons, List.map_cons, map_monoLetter_map_monoPair w, monoLetter_monoPair]

/-! ### Normal words -/

section Normal

variable [LinearOrder (Letter (Fin n ⊕ (I ⊕ I)))]

/-- **A word whose letters increase and whose odd letters are not repeated is normal.** -/
theorem isNormal_of_pairwise {w : List (Letter (Fin n ⊕ (I ⊕ I)))} (h1 : w.Pairwise (· ≤ ·))
    (h2 : ∀ x, linePar n p (ofLex x).2 = Parity.odd → w.count x ≤ 1) :
    IsNormal (commOPE_isLie (R := K) (linePar n p)) w := by
  rw [isNormal_iff]
  refine List.Pairwise.isChain ((h1.and (pairwise_ne_of_count_le
    (P := fun x : Letter (Fin n ⊕ (I ⊕ I)) => linePar n p (ofLex x).2 = Parity.odd) fun x _ hx => h2 x hx)).imp ?_)
  rintro x y ⟨hxy, hne⟩ (h | ⟨e, ho⟩)
  · exact absurd hxy (not_le.mpr h)
  · exact hne e ho

/-- **In a normal word the letters increase, and odd letters are not repeated.** -/
theorem pairwise_of_isNormal {w : List (Letter (Fin n ⊕ (I ⊕ I)))}
    (hw : IsNormal (commOPE_isLie (R := K) (linePar n p)) w) :
    w.Pairwise (· ≤ ·) ∧ ∀ x, linePar n p (ofLex x).2 = Parity.odd → w.count x ≤ 1 := by
  rw [isNormal_iff] at hw
  have hp := pairwise_of_isChain (fun x y z hxy hyz => by
    simp only [not_or, not_lt, not_and] at hxy hyz ⊢
    refine ⟨hxy.1.trans hyz.1, fun e => ?_⟩
    subst e
    exact hxy.2 (le_antisymm hxy.1 hyz.1)) hw
  exact ⟨hp.imp fun h => not_lt.mp fun h' => h (Or.inl h'), fun x hx =>
    count_le_one_of_pairwise (fun h => h (Or.inr ⟨rfl, hx⟩)) hp⟩

variable (K n p) in
/-- **The normal monomials in the letters of `P`**: the normal words of the algebra of the letters (`NormalWord`), for
the given order of the letters, all of whose letters belong to `P`. -/
def MonoIndex (P : Set ((Fin n ⊕ (I ⊕ I)) × ℤ)) : Type :=
  {w : NormalWord (commOPE_isLie (R := K) (linePar n p)) // ∀ x ∈ w.1, monoPair x ∈ P}

variable {P : Set ((Fin n ⊕ (I ⊕ I)) × ℤ)}

/-- **The normal word of a list of letters** of `P` without repeated odd letters: its letters in increasing order. -/
def monoOf (hP : ∀ z ∈ P, z.2 < 0) (L : List ((Fin n ⊕ (I ⊕ I)) × ℤ)) (hL : ∀ z ∈ L, z ∈ P)
    (hodd : ∀ z, linePar n p z.1 = Parity.odd → L.count z ≤ 1) : MonoIndex K n p P :=
  ⟨⟨(L.map monoLetter).insertionSort (· ≤ ·), fun x hx => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ((List.perm_insertionSort _ _).mem_iff.mp hx)
      exact hP z (hL z hz),
    isNormal_of_pairwise (List.pairwise_insertionSort _ _) fun x hx => by
      rw [(List.perm_insertionSort _ _).count_eq, ← monoLetter_monoPair x,
        List.count_map_of_injective _ _ monoLetter_injective]
      exact hodd _ hx⟩, fun x hx => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ((List.perm_insertionSort _ _).mem_iff.mp hx)
    exact hL z hz⟩

variable (hP : ∀ z ∈ P, z.2 < 0)

/-- The letters of the normal word of a list are the letters of the list, in another order. -/
theorem perm_monoOf (L : List ((Fin n ⊕ (I ⊕ I)) × ℤ)) (hL : ∀ z ∈ L, z ∈ P)
    (hodd : ∀ z, linePar n p z.1 = Parity.odd → L.count z ≤ 1) :
    ((monoOf (K := K) hP L hL hodd).1.1.map monoPair).Perm L := by
  have h := (List.perm_insertionSort (· ≤ ·) (L.map monoLetter)).map monoPair
  rw [map_monoPair_map_monoLetter] at h
  exact h

/-- **Two lists with the same normal word are permutations of each other.** -/
theorem perm_of_monoOf_eq {L L' : List ((Fin n ⊕ (I ⊕ I)) × ℤ)} (hL : ∀ z ∈ L, z ∈ P) (hL' : ∀ z ∈ L', z ∈ P)
    (hodd : ∀ z, linePar n p z.1 = Parity.odd → L.count z ≤ 1)
    (hodd' : ∀ z, linePar n p z.1 = Parity.odd → L'.count z ≤ 1)
    (h : monoOf (K := K) hP L hL hodd = monoOf hP L' hL' hodd') : L.Perm L' :=
  (perm_monoOf hP L hL hodd).symm.trans (by rw [h]; exact perm_monoOf hP L' hL' hodd')

/-- **Two lists that are permutations of each other have the same normal word.** -/
theorem monoOf_eq_of_perm {L L' : List ((Fin n ⊕ (I ⊕ I)) × ℤ)} (hL : ∀ z ∈ L, z ∈ P) (hL' : ∀ z ∈ L', z ∈ P)
    (hodd : ∀ z, linePar n p z.1 = Parity.odd → L.count z ≤ 1)
    (hodd' : ∀ z, linePar n p z.1 = Parity.odd → L'.count z ≤ 1) (h : L.Perm L') :
    monoOf (K := K) hP L hL hodd = monoOf hP L' hL' hodd' := by
  refine Subtype.ext (Subtype.ext ?_)
  change (L.map monoLetter).insertionSort (· ≤ ·) = (L'.map monoLetter).insertionSort (· ≤ ·)
  refine List.Perm.eq_of_pairwise (fun x y _ _ hxy hyx => le_antisymm hxy hyx) (List.pairwise_insertionSort _ _)
    (List.pairwise_insertionSort _ _) ?_
  exact ((List.perm_insertionSort _ _).trans (h.map _)).trans (List.perm_insertionSort _ _).symm

omit [DecidableEq I] in
/-- The letters of a normal monomial belong to `P`. -/
theorem mem_of_monoIndex (w : MonoIndex K n p P) : ∀ z ∈ w.1.1.map monoPair, z ∈ P := fun z hz => by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
  exact w.2 x hx

/-- The odd letters of a normal monomial are not repeated. -/
theorem count_of_monoIndex (w : MonoIndex K n p P) :
    ∀ z, linePar n p z.1 = Parity.odd → (w.1.1.map monoPair).count z ≤ 1 := fun z hz => by
  rw [← monoPair_monoLetter z, List.count_map_of_injective _ _ (fun x y e => by
    rw [← monoLetter_monoPair x, e, monoLetter_monoPair])]
  exact (pairwise_of_isNormal w.1.2.2).2 _ hz

/-- **Every normal monomial is the normal word of its letters.** -/
theorem monoOf_monoIndex (w : MonoIndex K n p P) :
    monoOf hP (w.1.1.map monoPair) (mem_of_monoIndex w) (count_of_monoIndex w) = w := by
  refine Subtype.ext (Subtype.ext ?_)
  change ((w.1.1.map monoPair).map monoLetter).insertionSort (· ≤ ·) = w.1.1
  rw [map_monoLetter_map_monoPair]
  exact (pairwise_of_isNormal w.1.2.2).1.insertionSort_eq

/-- **A monomial is zero, or a sign times the normal word of its letters.** If it is not zero, its odd letters are not
repeated, because the square of an odd letter is zero. -/
theorem word_eq_zero_or_smul {L : List ((Fin n ⊕ (I ⊕ I)) × ℤ)} (hL : ∀ z ∈ L, z ∈ P) :
    Voa.word (commOPE K (linePar n p)) L = 0 ∨
      ∃ hodd : (∀ z, linePar n p z.1 = Parity.odd → L.count z ≤ 1), ∃ ε : K, ε * ε = 1 ∧
        Voa.word (commOPE K (linePar n p)) L =
          ε • lword (commOPE K (linePar n p)) (monoOf (K := K) hP L hL hodd).1.1 := by
  have : CharZero K := algebraRat.charZero K
  by_cases h0 : Voa.word (commOPE K (linePar n p)) L = 0
  · exact Or.inl h0
  have hodd : ∀ z, linePar n p z.1 = Parity.odd → L.count z ≤ 1 := fun z hz => by
    have hnd := nodup_filter_of_word_ne_zero (P := fun x : (Fin n ⊕ (I ⊕ I)) × ℤ => linePar n p x.1 = Parity.odd)
      (fun x hx => hx) h0
    have h1 := List.nodup_iff_count_le_one.mp hnd z
    rwa [List.count_filter (by simpa using hz)] at h1
  obtain ⟨ε, hε, e⟩ := word_perm (K := K) (perm_monoOf (K := K) hP L hL hodd).symm
  exact Or.inr ⟨hodd, ε, hε, e.trans (by rw [lword_eq_word])⟩

end Normal

/-! ### The basis -/

section Basis

variable [LinearOrder (Letter (Fin n ⊕ (I ⊕ I)))] {P : Set ((Fin n ⊕ (I ⊕ I)) × ℤ)}

variable (K J P) in
/-- **The vectors `m_j ⊗ w`** of the basis of `ρ ⊗ F_P`, for the basis vectors `j` of `ρ` and the normal monomials `w`
in the letters of `P`. -/
def monoVec (x : J × MonoIndex K n p P) : (J →₀ K) ⊗[K] LineFree K n p :=
  Finsupp.single x.1 1 ⊗ₜ lword (commOPE K (linePar n p)) x.2.1.1

omit [DecidableEq I] in
/-- **The vectors `m_j ⊗ w` are linearly independent**, if the creation operators come first in the order of the
letters. -/
theorem linearIndependent_monoVec [CreationFirst (Fin n ⊕ (I ⊕ I))] :
    LinearIndependent K (monoVec (p := p) K J P) := by
  have hli := ((Finsupp.basisSingleOne (R := K) (ι := J)).tensorProduct
    (LinearOPE.basis (commOPE_isLie (R := K) (linePar n p)))).linearIndependent.comp
      (fun x : J × MonoIndex K n p P => (x.1, x.2.1)) fun x y e => by
        obtain ⟨e1, e2⟩ := Prod.mk.inj e
        exact Prod.ext e1 (Subtype.ext e2)
  convert hli using 1
  funext x
  rw [Function.comp_apply, Module.Basis.tensorProduct_apply, Finsupp.coe_basisSingleOne, LinearOPE.basis_apply]
  rfl

/-- **The vectors `m_j ⊗ w` span `ρ ⊗ F_P`.** -/
theorem span_monoVec (hP : ∀ z ∈ P, z.2 < 0) :
    Submodule.span K (Set.range (monoVec (p := p) K J P)) =
      tensorIn (J →₀ K) (letterSpan (commOPE K (linePar n p)) P) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (tensorIn_le fun u f hf => ?_)
  · rintro _ ⟨x, rfl⟩
    exact tmul_mem_tensorIn _ (Submodule.subset_span ⟨x.2.1.1.map monoPair, mem_of_monoIndex x.2, lword_eq_word _⟩)
  · refine (Submodule.span_le (p := (Submodule.span K (Set.range (monoVec (p := p) K J P))).comap
      (TensorProduct.mk K _ _ u))).mpr ?_ hf
    rintro _ ⟨L, hL, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, TensorProduct.mk_apply]
    induction u using Finsupp.induction_linear with
    | zero => rw [TensorProduct.zero_tmul]; exact zero_mem _
    | add u v hu hv => rw [TensorProduct.add_tmul]; exact add_mem hu hv
    | single j c =>
      have h3 : Finsupp.single j c = c • Finsupp.single j (1 : K) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [h3, ← TensorProduct.smul_tmul']
      refine Submodule.smul_mem _ c ?_
      rcases word_eq_zero_or_smul (K := K) hP hL with h0 | ⟨hodd, ε, -, e⟩
      · rw [h0, TensorProduct.tmul_zero]
        exact zero_mem _
      · rw [e, TensorProduct.tmul_smul]
        exact Submodule.smul_mem _ ε (Submodule.subset_span ⟨(j, monoOf hP L hL hodd), rfl⟩)

omit [DecidableEq I] in
/-- **The vectors of the basis are eigenvectors of the energy**, the operator of the weights `k` of the basis of `ρ`
and of the degrees `δ` of the letters. -/
theorem modeEnergy_monoVec (δ : Fin n ⊕ (I ⊕ I) → ℤ → ℤ) (k : J → ℤ) (x : J × MonoIndex K n p P) :
    modeEnergy n p δ k (monoVec K J P x) =
      ((k x.1 + wordDeg δ (x.2.1.1.map monoPair) : ℤ) : K) • monoVec K J P x := by
  have h2 : wtOp K k (Finsupp.single x.1 1) = (k x.1 : K) • Finsupp.single x.1 1 := by
    rw [wtOp, Finsupp.linearCombination_single, one_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [monoVec, modeEnergy_tmul, h2, lword_eq_word, degOp_word, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
    ← add_smul, Int.cast_add]

omit [LinearOrder (Letter (Fin n ⊕ (I ⊕ I)))] in
/-- The letters `x_a` and `y_a` are multiplied by `∓1` by the diagonal matrix unit `E_aa`, the other letters by `0`. -/
theorem lineAct_diag (a : I) (g : Fin n ⊕ (I ⊕ I)) (m : ℤ) (v : LineFree K n p) : ∃ d : K,
    Finsupp.linearCombination K (fun c => Voa.op (commOPE K (linePar n p)) c m v) (lineAct K n p (a, a) g) =
      d • Voa.op (commOPE K (linePar n p)) g m v := by
  rcases g with s | c | c
  · exact ⟨0, by rw [zero_smul]; exact map_zero _⟩
  · by_cases h : a = c
    · subst h
      refine ⟨-Parity.koszulSign K (p a + p a) (p a), ?_⟩
      change Finsupp.linearCombination K _ (if a = a then -Parity.koszulSign K (p a + p a) (p a) •
        Finsupp.single (Sum.inr (Sum.inl a) : Fin n ⊕ (I ⊕ I)) (1 : K) else 0) = _
      rw [ite_eq_left rfl, map_smul, Finsupp.linearCombination_single, one_smul]
    · refine ⟨0, ?_⟩
      change Finsupp.linearCombination K _ (if a = c then -Parity.koszulSign K (p a + p a) (p c) •
        Finsupp.single (Sum.inr (Sum.inl a) : Fin n ⊕ (I ⊕ I)) (1 : K) else 0) = _
      rw [ite_eq_right h, map_zero, zero_smul]
  · by_cases h : a = c
    · subst h
      refine ⟨1, ?_⟩
      change Finsupp.linearCombination K _ (if a = a then
        Finsupp.single (Sum.inr (Sum.inr a) : Fin n ⊕ (I ⊕ I)) (1 : K) else 0) = _
      rw [ite_eq_left rfl, Finsupp.linearCombination_single, one_smul]
    · refine ⟨0, ?_⟩
      change Finsupp.linearCombination K _ (if a = c then
        Finsupp.single (Sum.inr (Sum.inr a) : Fin n ⊕ (I ⊕ I)) (1 : K) else 0) = _
      rw [ite_eq_right h, map_zero, zero_smul]

omit [LinearOrder (Letter (Fin n ⊕ (I ⊕ I)))] in
/-- **A diagonal matrix unit multiplies a monomial by a number**: the number of its letters `y_a` minus the number of
its letters `x_a`. -/
theorem lineDer_diag_word (a : I) : ∀ L : List ((Fin n ⊕ (I ⊕ I)) × ℤ), ∃ e : K,
    lineDer K n p (a, a) (Voa.word (commOPE K (linePar n p)) L) = e • Voa.word (commOPE K (linePar n p)) L
  | [] => ⟨0, by
    change lineDer K n p (a, a) (Voa.vac _) = (0 : K) • Voa.vac _
    rw [lineDer_vac, zero_smul]⟩
  | z :: L => by
    obtain ⟨e, he⟩ := lineDer_diag_word a L
    obtain ⟨d, hd⟩ := lineAct_diag (K := K) (n := n) (p := p) a z.1 z.2 (Voa.word _ L)
    refine ⟨e + d, ?_⟩
    rw [Voa.word_cons, lineDer_op, he, map_smul, hd, Parity.add_self, Parity.koszulSign_even_left, one_smul,
      add_smul]

/-- **The vectors of the basis are eigenvectors of the charge** `∑_a lineOp (a, a)`. -/
theorem lineCharge_monoVec [Fintype I] (τ : GlRep K p J) (x : J × MonoIndex K n p P) :
    ∃ e : K, lineCharge n τ (monoVec K J P x) = e • monoVec K J P x := by
  have hE : ∀ a : I, ∃ e : K, lineOp n τ (a, a) (monoVec K J P x) = e • monoVec K J P x := by
    intro a
    obtain ⟨e, he⟩ := lineDer_diag_word (K := K) (n := n) (p := p) a (x.2.1.1.map monoPair)
    refine ⟨τ.wt x.1 a + e, ?_⟩
    rw [monoVec, lword_eq_word, lineOp_tmul, he, τ.op_single, τ.act_diag, Parity.add_self, τ.signOp_even,
      one_smul, TensorProduct.tmul_smul, add_smul, ← Finsupp.smul_single_one, TensorProduct.smul_tmul',
      TensorProduct.smul_tmul']
  choose e he using hE
  refine ⟨∑ a, e a, ?_⟩
  rw [lineCharge, LinearMap.sum_apply, Finset.sum_smul]
  exact Finset.sum_congr rfl fun a _ => he a

end Basis

/-! ### The rank of the vectors of the basis -/

section Rank

variable [LinearOrder (Letter (Fin n ⊕ (I ⊕ I)))] [Fintype I] [Finite J]

/-- **The elements of rank smaller than `R` are combinations of the vectors of the basis of rank smaller than `R`**, if
`ρ` has a finite basis. The rank of `m_j ⊗ w` is the rank `flowLetterRank` of `m_j` plus the rank of the word `w`. -/
theorem absTensorLT_le_span_monoVec (q : Fin n) (g : Fin n → ℕ) (ρ : GlRep K (rowParity (n := n) p) J) (R : ℤ) :
    absTensorLT q g ρ R ≤ Submodule.span K (monoVec (n := n) (p := p) K J
      (biModes (k := 0) I g (rightFlow (flowDiagram g) n 0)) ''
      {x | (flowLetterRank q ρ x.1 : ℤ) + absWordRank q g (x.2.1.1.map monoPair) < R}) := by
  have hP : ∀ z ∈ biModes (k := 0) I g (rightFlow (flowDiagram g) n 0), z.2 < 0 := fun z hz => hz.1
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j, L, hL, hR, rfl⟩
  rcases word_eq_zero_or_smul (K := K) (n := n) (p := p) hP hL with h0 | ⟨hodd, ε, -, e⟩
  · rw [h0, TensorProduct.tmul_zero]
    exact zero_mem _
  · rw [e, TensorProduct.tmul_smul]
    refine Submodule.smul_mem _ ε (Submodule.subset_span ⟨(j, monoOf (n := n) hP L hL hodd), ?_, rfl⟩)
    change (flowLetterRank q ρ j : ℤ) +
      absWordRank q g ((monoOf (K := K) (n := n) (p := p) hP L hL hodd).1.1.map monoPair) < R
    rw [absWordRank_perm q g (perm_monoOf (K := K) (n := n) (p := p) hP L hL hodd)]
    exact hR

end Rank

end W1Infinity.BRST.Hook
