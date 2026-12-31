module

public import VertexAlgebraTools.OperatorProducts.JacobiCriterion
public import VertexAlgebraTools.LeadingTerms.Homotopies
public import VertexAlgebraTools.OperatorProducts.ProductWeights
public import Mathlib.Algebra.Lie.Basic

import Mathlib.Algebra.Lie.OfAssociative

/-!
# Lists of operator products with letters

Let `D` be a list of linear operator products of fields `a ∈ G`. If `D` satisfies skew-symmetry and the Jacobi identity,
then the simple poles without the vacuum terms, `[a, b] = ∑_c (D.lin a b)_c c`, define a Lie superalgebra with the basis
`G`. This is the bracket of the zero modes of the fields. Let `ρ` be a representation of this Lie superalgebra on the
space with the basis `m_j`, `j ∈ J` (`LetterRep`). The basis vectors are added to the list as additional fields, with
the operator products

    a(z) m_j(w) ~ (a·m_j)(w)/(z - w),        m_i(z) m_j(w) ~ 0.

This is the list `D.extend ρ`. The fields `m_j` are called *letters*. There is no condition on the vacuum terms of `D`,
that is on the levels.

* `IsLie.extend`: **if `D` satisfies skew-symmetry and the Jacobi identity, then so does `D.extend ρ`.** So the theorems
  on the vertex superalgebra `Voa D` also hold for `Voa (D.extend ρ)`.
* `Weight.extend`, `IsRank.extend`, `LetterHomotopy.extend`: conformal weights, ranks and homotopies of the generators
  of `D` extend to the letters.
* `LetterRep.ofLieModule`: a module of a Lie algebra `𝔤` of Mathlib, with a basis, is a representation in this sense, if
  the linear parts of the simple poles of `D` are the brackets of a basis of `𝔤`.

The Weyl module in the vertex superalgebra `Voa (D.extend ρ)` is defined in `WeylModules.Definition`.

*Proof of the Jacobi identity.* For three fields of which exactly one is a letter it says that `ρ` is a representation.
If two or three of them are letters, all terms vanish.

*Source.* In the language of conformal algebras `D.extend ρ` is a split extension by a module with the bracket zero, see
Bakalov, Kac and Voronov, *Cohomology of conformal algebras*, arXiv:math/9803022v2, Theorem 3.1, part 4. The module is
the module `M_U` of the representation `U` in Example 1.1 there.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.LinearOPE

open VertexSuperAlgebra

/-! ### The extended list -/

section Extend

variable {R G J : Type*} [CommRing R]

/-- **A representation of the Lie superalgebra of the simple poles of `D`** on the space with the basis `m_j`, `j ∈ J`.
The vacuum terms of the operator products do not enter. -/
structure LetterRep (D : LinearOPE R G) (J : Type*) where
  /-- The parity of the basis vector `m_j`. -/
  par : J → Parity
  /-- The coordinates of the vectors `a·m_j = ∑_i (act a j)_i m_i`. -/
  act : G → J → J →₀ R
  /-- The action respects the parities. -/
  act_par : ∀ a j i, i ∈ (act a j).support → par i = D.par a + par j
  /-- The action of the bracket `[a, b]` is the supercommutator of the actions of `a` and `b`. -/
  act_lin : ∀ a b j, Finsupp.linearCombination R (fun c => act c j) (D.lin a b) =
    Finsupp.linearCombination R (act a) (act b j) - D.sg a b • Finsupp.linearCombination R (act b) (act a j)

/-- **The list `D` with the letters `m_j`**: `a(z)m_j(w) ~ (a·m_j)(w)/(z-w)` and `m_i(z)m_j(w) ~ 0`. -/
def extend (D : LinearOPE R G) (ρ : LetterRep D J) : LinearOPE R (G ⊕ J) where
  par := Sum.elim D.par ρ.par
  lin
    | .inl a, .inl b => (D.lin a b).mapDomain .inl
    | .inl a, .inr j => (ρ.act a j).mapDomain .inr
    | .inr j, .inl a => -Parity.koszulSign R (D.par a) (ρ.par j) • (ρ.act a j).mapDomain .inr
    | .inr _, .inr _ => 0
  simple
    | .inl a, .inl b => D.simple a b
    | _, _ => 0
  double
    | .inl a, .inl b => D.double a b
    | _, _ => 0
  lin_par := by
    classical
    rintro (a | j) (b | i) c hc
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc)
      exact D.lin_par _ _ d hd
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc)
      exact ρ.act_par _ _ d hd
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.support_smul hc))
      change ρ.par d = ρ.par j + D.par b
      rw [ρ.act_par _ _ d hd]
      cases D.par b <;> cases ρ.par j <;> rfl
    · simp at hc
  simple_par := by
    rintro (a | j) (b | i) h
    · exact D.simple_par a b h
    all_goals rfl
  double_par := by
    rintro (a | j) (b | i) h
    · exact D.double_par a b h
    all_goals rfl

variable {D : LinearOPE R G} (ρ : LetterRep D J)

/-- The simple pole of two fields of `D` in the extended list. -/
theorem extend_lin_inl_inl (a b : G) : (D.extend ρ).lin (.inl a) (.inl b) = (D.lin a b).mapDomain .inl := rfl

/-- The simple pole of a field of `D` with a letter. -/
theorem extend_lin_inl_inr (a : G) (j : J) : (D.extend ρ).lin (.inl a) (.inr j) = (ρ.act a j).mapDomain .inr := rfl

/-- The simple pole of a letter with a field of `D`. -/
theorem extend_lin_inr_inl (a : G) (j : J) : (D.extend ρ).lin (.inr j) (.inl a) =
    -Parity.koszulSign R (D.par a) (ρ.par j) • (ρ.act a j).mapDomain .inr := rfl

/-- The operator products of two letters are regular. -/
theorem extend_lin_inr_inr (i j : J) : (D.extend ρ).lin (.inr i) (.inr j) = 0 := rfl

/-- A generator in the simple pole of two generators of the extended list is a field of `D` in the simple pole of two
fields of `D`, or it is a letter in `a·m_j`, where `a` and `m_j` are the two generators. -/
theorem of_mem_support_extend_lin {x y z : G ⊕ J} (h : z ∈ ((D.extend ρ).lin x y).support) :
    (∃ a b, x = .inl a ∧ y = .inl b ∧ ∃ c ∈ (D.lin a b).support, z = .inl c) ∨
      ∃ a j, (x = .inl a ∧ y = .inr j ∨ x = .inr j ∧ y = .inl a) ∧ ∃ i ∈ (ρ.act a j).support, z = .inr i := by
  classical
  rcases x with a | i <;> rcases y with b | j
  · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h)
    exact Or.inl ⟨a, b, rfl, rfl, d, hd, rfl⟩
  · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h)
    exact Or.inr ⟨a, j, Or.inl ⟨rfl, rfl⟩, d, hd, rfl⟩
  · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.support_smul h))
    exact Or.inr ⟨b, i, Or.inr ⟨rfl, rfl⟩, d, hd, rfl⟩
  · rw [extend_lin_inr_inr] at h; simp at h

/-! ### The Jacobi identity -/

private theorem linComb_inl {M : Type*} [AddCommGroup M] [Module R M] (v : G ⊕ J → M) (l : G →₀ R) :
    Finsupp.linearCombination R v (l.mapDomain .inl) = Finsupp.linearCombination R (fun x => v (.inl x)) l :=
  Finsupp.linearCombination_mapDomain ..

private theorem linComb_inr {M : Type*} [AddCommGroup M] [Module R M] (v : G ⊕ J → M) (l : J →₀ R) :
    Finsupp.linearCombination R v (l.mapDomain .inr) = Finsupp.linearCombination R (fun x => v (.inr x)) l :=
  Finsupp.linearCombination_mapDomain ..

private theorem linComb_mapDomain {ι H H' : Type*} (g : H → H') (v : ι → H →₀ R) (l : ι →₀ R) :
    Finsupp.linearCombination R (fun x => (v x).mapDomain g) l = (Finsupp.linearCombination R v l).mapDomain g :=
  (map_linComb (Finsupp.lmapDomain R R g) v l).symm

/-- The bracket `[l, a]` for a combination `l` of letters of the same parity `r` and a field `a`. -/
private theorem linComb_rl (a : G) {r : Parity} {l : J →₀ R} (hl : ∀ i ∈ l.support, ρ.par i = r) :
    Finsupp.linearCombination R (fun i => (D.extend ρ).lin (.inr i) (.inl a)) l =
      -Parity.koszulSign R (D.par a) r • (Finsupp.linearCombination R (ρ.act a) l).mapDomain .inr := by
  rw [← linComb_mapDomain, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.smul_sum]
  refine Finsupp.sum_congr fun i hi => ?_
  rw [extend_lin_inr_inl, hl i hi, smul_comm]

private theorem linComb_lr (a : G →₀ R) (j : J) :
    Finsupp.linearCombination R (fun x => (D.extend ρ).lin (.inl x) (.inr j)) a =
      (Finsupp.linearCombination R (fun x => ρ.act x j) a).mapDomain .inr := by
  rw [← linComb_mapDomain]; rfl

private theorem linComb_rr (l : J →₀ R) (j : J) :
    Finsupp.linearCombination R (fun x => (D.extend ρ).lin (.inr x) (.inr j)) l = 0 := linComb_eq_zero (fun _ => rfl) l

/-- The vacuum terms that belong to three generators vanish, if one of them is a letter. -/
private theorem linComb_zero_of_letter {f : G ⊕ J → G ⊕ J → R} (h1 : ∀ j x, f (.inr j) x = 0)
    (h2 : ∀ x j, f x (.inr j) = 0) {a b c : G ⊕ J} (h : a.isRight ∨ b.isRight ∨ c.isRight) :
    Finsupp.linearCombination R (fun x => f x c) ((D.extend ρ).lin a b) = 0 := by
  rcases c with c | k
  · rcases a with a | i <;> rcases b with b | j
    · simp at h
    · rw [extend_lin_inl_inr, linComb_inr]; exact linComb_eq_zero (fun x => h1 x _) _
    · rw [extend_lin_inr_inl, map_smul, linComb_inr, linComb_eq_zero (fun x => h1 x _), smul_zero]
    · exact map_zero _
  · exact linComb_eq_zero (fun x => h2 x k) _

/-- The Jacobi identity for the simple poles of the extended list. -/
private theorem extend_lin_jacobi (h : IsLie D) (a b c : G ⊕ J) :
    Finsupp.linearCombination R (fun x => (D.extend ρ).lin x c) ((D.extend ρ).lin a b) +
      ((D.extend ρ).sg a b * (D.extend ρ).sg a c) •
        Finsupp.linearCombination R (fun x => (D.extend ρ).lin x a) ((D.extend ρ).lin b c) =
      (D.extend ρ).sg b c • Finsupp.linearCombination R (fun x => (D.extend ρ).lin x b) ((D.extend ρ).lin a c) := by
  have par : ∀ a j, ∀ i ∈ (ρ.act a j).support, ρ.par i = D.par a + ρ.par j := ρ.act_par
  rcases a with a | i <;> rcases b with b | j <;> rcases c with c | k
  -- three fields of `D`: the Jacobi identity of `D`
  · simp only [extend_lin_inl_inl, linComb_inl, linComb_mapDomain]
    change _ + (D.sg a b * D.sg a c) • _ = D.sg b c • _
    rw [← Finsupp.mapDomain_smul, ← Finsupp.mapDomain_smul, ← Finsupp.mapDomain_add, h.lin_jacobi]
  -- exactly one letter: `ρ` is a representation; the signs are compared for all parities
  · rw [extend_lin_inl_inl, linComb_inl, linComb_lr, extend_lin_inl_inr, linComb_inr, linComb_rl ρ a (par b k),
      extend_lin_inl_inr, linComb_inr, linComb_rl ρ b (par a k), ρ.act_lin]
    simp only [sub_eq_add_neg, ← neg_smul, Finsupp.mapDomain_add, Finsupp.mapDomain_smul]
    change _ + _ + (Parity.koszulSign R (D.par a) (D.par b) * Parity.koszulSign R (D.par a) (ρ.par k)) • _ =
      Parity.koszulSign R (D.par b) (ρ.par k) • _
    unfold sg
    generalize D.par a = x; generalize D.par b = y; generalize ρ.par k = z
    cases x <;> cases y <;> cases z <;> simp [Parity.koszulSign]
  · rw [extend_lin_inl_inr, linComb_inr, linComb_rl ρ c (par a j), extend_lin_inr_inl, map_smul, linComb_inr,
      linComb_rl ρ a (par c j), extend_lin_inl_inl, linComb_inl, linComb_lr, ρ.act_lin]
    simp only [sub_eq_add_neg, ← neg_smul, Finsupp.mapDomain_add, Finsupp.mapDomain_smul]
    change _ + (Parity.koszulSign R (D.par a) (ρ.par j) * Parity.koszulSign R (D.par a) (D.par c)) • _ =
      Parity.koszulSign R (ρ.par j) (D.par c) • _
    unfold sg
    generalize D.par a = x; generalize D.par c = y; generalize ρ.par j = z
    cases x <;> cases y <;> cases z <;> simp [Parity.koszulSign] <;> abel
  -- two letters: all terms vanish
  · rw [extend_lin_inl_inr, linComb_inr, linComb_rr, extend_lin_inr_inr, map_zero, extend_lin_inl_inr, linComb_inr,
      linComb_rr]
    simp
  -- exactly one letter
  · rw [extend_lin_inr_inl, map_smul, linComb_inr, linComb_rl ρ c (par b i), extend_lin_inl_inl, linComb_inl,
      linComb_lr, ρ.act_lin, extend_lin_inr_inl, map_smul, linComb_inr, linComb_rl ρ b (par c i)]
    simp only [sub_eq_add_neg, ← neg_smul, Finsupp.mapDomain_add, Finsupp.mapDomain_smul]
    change _ + (Parity.koszulSign R (ρ.par i) (D.par b) * Parity.koszulSign R (ρ.par i) (D.par c)) • _ =
      Parity.koszulSign R (D.par b) (D.par c) • _
    unfold sg
    generalize D.par b = x; generalize D.par c = y; generalize ρ.par i = z
    cases x <;> cases y <;> cases z <;> simp [Parity.koszulSign]
  -- two or three letters
  · rw [extend_lin_inr_inl, map_smul, linComb_inr, linComb_rr, extend_lin_inl_inr, linComb_inr, linComb_rr,
      extend_lin_inr_inr, map_zero]
    simp
  · rw [extend_lin_inr_inr, map_zero, extend_lin_inr_inl, map_smul, linComb_inr, linComb_rr, extend_lin_inr_inl,
      map_smul, linComb_inr, linComb_rr]
    simp
  · rw [extend_lin_inr_inr, extend_lin_inr_inr, extend_lin_inr_inr, map_zero, map_zero, map_zero]
    simp

/-- **The list with letters satisfies skew-symmetry and the Jacobi identity**, if `D` does. -/
theorem IsLie.extend (h : IsLie D) : IsLie (D.extend ρ) where
  lin_skew := by
    rintro (a | i) (b | j)
    · rw [extend_lin_inl_inl, extend_lin_inl_inl, h.lin_skew, Finsupp.mapDomain_smul]; rfl
    · exact extend_lin_inr_inl ρ a j
    · rw [extend_lin_inl_inr, extend_lin_inr_inl]
      change _ = -Parity.koszulSign R (ρ.par i) (D.par b) • _
      rw [Parity.koszulSign_comm R (ρ.par i), smul_smul, neg_mul_neg, Parity.koszulSign_mul_self, one_smul]
    · exact (smul_zero _).symm
  simple_skew := by
    rintro (a | i) (b | j)
    · exact h.simple_skew a b
    all_goals exact (mul_zero _).symm
  double_symm := by
    rintro (a | i) (b | j)
    · exact h.double_symm a b
    all_goals exact (mul_zero _).symm
  lin_jacobi := extend_lin_jacobi ρ h
  simple_jacobi := by
    have h0 : ∀ a b c : G ⊕ J, a.isRight ∨ b.isRight ∨ c.isRight →
        Finsupp.linearCombination R (fun x => (D.extend ρ).simple x c) ((D.extend ρ).lin a b) = 0 := fun _ _ _ =>
      linComb_zero_of_letter ρ (fun _ x => by cases x <;> rfl) fun x _ => by cases x <;> rfl
    rintro (a | i) (b | j) (c | k)
    · simp only [extend_lin_inl_inl, linComb_inl]
      exact h.simple_jacobi a b c
    all_goals rw [h0 _ _ _ (by simp), h0 _ _ _ (by simp), h0 _ _ _ (by simp), mul_zero, mul_zero, add_zero]
  double_inv := by
    have h0 : ∀ a b c : G ⊕ J, a.isRight ∨ b.isRight ∨ c.isRight →
        Finsupp.linearCombination R (fun x => (D.extend ρ).double x c) ((D.extend ρ).lin a b) = 0 := fun _ _ _ =>
      linComb_zero_of_letter ρ (fun _ x => by cases x <;> rfl) fun x _ => by cases x <;> rfl
    rintro (a | i) (b | j) (c | k)
    · simp only [extend_lin_inl_inl, linComb_inl]
      exact h.double_inv a b c
    all_goals rw [h0 _ _ _ (by simp), h0 _ _ _ (by simp), mul_zero]

/-! ### Weights and ranks -/

/-- **Conformal weights of the letters.** The letter `m_j` gets the weight `k j`. The zero mode of a field `a` changes
the conformal weight by the weight of `a` minus the weight of the translation operator, so its action on the letters has
to change the weights `k j` by this number. For example, if all fields that act on the letters have the conformal weight
one, then one can give the same weight to all letters. -/
def Weight.extend (w : Weight D) (ρ : LetterRep D J) (k : J → ℕ)
    (hk : ∀ a j i, i ∈ (ρ.act a j).support → k i + w.scale = w.wt a + k j) : Weight (D.extend ρ) where
  scale := w.scale
  wt := Sum.elim w.wt k
  lin x y z hz := by
    rcases of_mem_support_extend_lin ρ hz with ⟨a, b, rfl, rfl, c, hc, rfl⟩ | ⟨a, j, h, i, hi, rfl⟩
    · exact w.lin a b c hc
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hk a j i hi
      · exact (hk a j i hi).trans (Nat.add_comm _ _)
  simple := by
    rintro (a | i) (b | j) h
    · exact w.simple a b h
    all_goals rfl
  double := by
    rintro (a | i) (b | j) h
    · exact w.double a b h
    all_goals rfl

/-- **Ranks of the letters.** The letter `m_j` gets the rank `r' j`. The action of a field `a` has to raise the ranks of
the letters by less than the rank of `a`. -/
theorem IsRank.extend {r : G → ℕ} (h : IsRank D r) (ρ : LetterRep D J) {r' : J → ℕ}
    (hr : ∀ a j i, i ∈ (ρ.act a j).support → r' i < r a + r' j) : IsRank (D.extend ρ) (Sum.elim r r') where
  lin x y z hz := by
    rcases of_mem_support_extend_lin ρ hz with ⟨a, b, rfl, rfl, c, hc, rfl⟩ | ⟨a, j, h1, i, hi, rfl⟩
    · exact h.lin a b c hc
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hr a j i hi
      · exact (hr a j i hi).trans_eq (Nat.add_comm _ _)
  const := by
    rintro (a | i) (b | j) hc
    · exact h.const a b hc
    all_goals simp [LinearOPE.extend] at hc

end Extend

/-! ### Homotopies -/

section Homotopy

variable {K G J : Type*} [Field K] {par : G → Parity} {r : G → ℕ}

private theorem linComb_ext (A : G → G →₀ K) (l : G →₀ K) :
    Finsupp.linearCombination K (Sum.elim (fun a => (A a).mapDomain .inl) fun _ : J => (0 : G ⊕ J →₀ K))
      (l.mapDomain .inl) = (Finsupp.linearCombination K A l).mapDomain .inl := by
  rw [Finsupp.linearCombination_mapDomain]
  exact (map_linComb (Finsupp.lmapDomain K K Sum.inl) A l).symm

private theorem anticomm_ext (d k : G → G →₀ K) (x : G ⊕ J) :
    letterAnticomm (Sum.elim (fun a => (d a).mapDomain .inl) fun _ : J => (0 : G ⊕ J →₀ K))
      (Sum.elim (fun a => (k a).mapDomain .inl) fun _ => 0) x =
        Sum.elim (fun a => (letterAnticomm d k a).mapDomain .inl) (fun _ => 0) x := by
  unfold letterAnticomm
  rcases x with a | j
  · simp only [Sum.elim_inl]
    rw [linComb_ext, linComb_ext, ← Finsupp.mapDomain_add]
  · simp only [Sum.elim_inr, map_zero, add_zero]

/-- **The homotopy with letters.** A differential with a homotopy on the span of the generators of `D` extends to the
generators of the list with letters: the differential and the homotopy annihilate the letters `m_j`. -/
def LetterHomotopy.extend (H : LetterHomotopy K par r) (par' : J → Parity) (r' : J → ℕ) :
    LetterHomotopy K (Sum.elim par par') (Sum.elim r r') where
  d := Sum.elim (fun a => (H.d a).mapDomain .inl) fun _ => 0
  k := Sum.elim (fun a => (H.k a).mapDomain .inl) fun _ => 0
  d_mem := by
    classical
    rintro (a | j) c hc
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc)
      exact H.d_mem a e he
    · simp at hc
  k_mem := by
    classical
    rintro (a | j) c hc
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc)
      exact H.k_mem a e he
    · simp at hc
  d_d := by
    rintro (a | j)
    · exact (linComb_ext H.d (H.d a)).trans (by rw [H.d_d, Finsupp.mapDomain_zero])
    · exact map_zero _
  idem := by
    rintro (a | j)
    · rw [funext (anticomm_ext (J := J) H.d H.k)]
      exact (linComb_ext _ _).trans (congrArg _ (H.idem a))
    · rw [funext (anticomm_ext (J := J) H.d H.k)]
      exact map_zero _

variable (H : LetterHomotopy K par r) (par' : J → Parity) (r' : J → ℕ)

/-- On the generators of `D` the extended differential has the values of the given differential. -/
theorem LetterHomotopy.extend_d_inl (a : G) : (H.extend par' r').d (.inl a) = (H.d a).mapDomain .inl := rfl

/-- The extended differential annihilates the letters `m_j`. -/
theorem LetterHomotopy.extend_d_inr (j : J) : (H.extend par' r').d (.inr j) = 0 := rfl

/-- On the generators of `D` the anticommutator `n = dk + kd` of the extended operators has the values of the
anticommutator of the given operators. -/
theorem LetterHomotopy.extend_n_inl (a : G) : (H.extend par' r').n (.inl a) = (H.n a).mapDomain .inl :=
  anticomm_ext H.d H.k (.inl a)

/-- The anticommutator `n = dk + kd` is zero on the letters `m_j`. -/
theorem LetterHomotopy.extend_n_inr (j : J) : (H.extend par' r').n (.inr j) = 0 := anticomm_ext H.d H.k (.inr j)

end Homotopy

/-! ### Modules of a Lie algebra -/

section LieModule

variable {R G J 𝔤 E : Type*} [CommRing R] [LieRing 𝔤] [LieAlgebra R 𝔤] [AddCommGroup E] [Module R E]
  [LieRingModule 𝔤 E] [LieModule R 𝔤 E] {D : LinearOPE R G}

/-- **A module of a Lie algebra as a representation** in the sense of `LetterRep`. Let the generators of `D` be even,
and let the linear parts of their simple poles be the brackets of the basis vectors `b_a` of a Lie algebra `𝔤`, for
example for the currents of `𝔤` at any level. Let `E` be a module of `𝔤` with the basis `m_j`. The numbers `act a j` are
the coordinates of the vectors `b_a·m_j`. -/
def LetterRep.ofLieModule (b : Module.Basis G R 𝔤) (hp : ∀ a, D.par a = .even)
    (hD : ∀ a c, D.lin a c = b.repr ⁅b a, b c⁆) (m : Module.Basis J R E) : LetterRep D J where
  par _ := .even
  act a j := m.repr ⁅b a, m j⁆
  act_par a _ _ _ := by rw [hp]; rfl
  act_lin a c j := by
    -- the coordinates of `x·m_j` are linear in `x`, and those of `x·e` are linear in `e`
    have h1 (x : 𝔤) : Finsupp.linearCombination R (fun c => m.repr ⁅b c, m j⁆) (b.repr x) = m.repr ⁅x, m j⁆ :=
      LinearMap.congr_fun (b.ext (f₁ := Finsupp.linearCombination R (fun c => m.repr ⁅b c, m j⁆) ∘ₗ b.repr.toLinearMap)
        (f₂ := m.repr.toLinearMap ∘ₗ (LieModule.toEnd R 𝔤 E : 𝔤 →ₗ[R] Module.End R E).flip (m j)) fun i => by simp) x
    have h2 (x : 𝔤) (e : E) : Finsupp.linearCombination R (fun j => m.repr ⁅x, m j⁆) (m.repr e) = m.repr ⁅x, e⁆ :=
      LinearMap.congr_fun (m.ext (f₁ := Finsupp.linearCombination R (fun j => m.repr ⁅x, m j⁆) ∘ₗ m.repr.toLinearMap)
        (f₂ := m.repr.toLinearMap ∘ₗ LieModule.toEnd R 𝔤 E x) fun i => by simp) e
    rw [hD, h1, h2, h2, lie_lie, map_sub, sg, hp a, Parity.koszulSign_even_left, one_smul]

end LieModule

end VertexAlgebraTools.LinearOPE
