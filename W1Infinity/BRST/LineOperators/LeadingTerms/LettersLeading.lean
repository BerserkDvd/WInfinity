module

public import W1Infinity.BRST.LeadingPart
public import W1Infinity.BRST.Weyl.Letters

/-!
# The leading part of the vectors of a Weyl module

Let `D` be a list of operator products that satisfies the Jacobi identity, with generators in the blocks `0, 1, 2, …`,
and let `m_j` be letters that carry a representation for `D`. Take the letters as an additional block with a larger
number, and let `Λ` be a map that assigns to every vector of the algebra with letters its leading part (`IsLeading`).
This is a polynomial in the generators outside of the block `0` and in the letters. Under the assumptions of
`LeadingPart` on the blocks there is such a map (`exists_leading`).

* `letterWords`: the span of the words `a₁₍ₘ₁₎ ⋯ aᵣ₍ₘᵣ₎ m_j₍₋₁₎|0⟩` with creation operators of the fields of `D` and one
  letter in the mode `-1` at the end. In the algebra with letters this is the Weyl module (`weyl`).
* `IsLeading.apply_mem_letterWords`: **the leading part of a vector of the Weyl module is a combination of words of this
  form**, in the algebra of the polynomials.
* `IsLeading.degOp_apply`: the leading part commutes with the operators that count integral degrees of the modes of the
  generators.

*Proof of the second statement.* Bring a word of this form into the order of the blocks by the relations of the mode
algebra. The letter at the end belongs to the last block, so it is not moved, and it is not changed. So the word is a
combination of ordered words of the same form. The leading part of an ordered word is the same word, or it is zero if
there is a generator of the block `0`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.LinearOPE

open W1Infinity.VOA W1Infinity.Algebra

variable {R G J : Type*} [CommRing R]

/-- **The words with one letter in the mode `-1` at the end**: the span of the words `a₁₍ₘ₁₎ ⋯ aᵣ₍ₘᵣ₎ m_j₍₋₁₎|0⟩` with
`mᵢ < 0`, where the `aᵢ` are generators that are not letters. -/
def letterWords (D : LinearOPE R (G ⊕ J)) : Submodule R D.Voa :=
  Submodule.span R {v | ∃ (l : List (G × ℤ)) (j : J), (∀ x ∈ l, x.2 < 0) ∧
    v = Voa.word D ((l.map fun x => (.inl x.1, x.2)) ++ [(.inr j, -1)])}

/-- **Induction for the words with one letter at the end**: a subspace that contains the letters `m_j₍₋₁₎|0⟩` and is
stable under the creation operators of the other generators contains the span of these words. -/
theorem letterWords_le {D : LinearOPE R (G ⊕ J)} {S : Submodule R D.Voa} (h0 : ∀ j, Voa.gen D (.inr j) ∈ S)
    (hS : ∀ a m v, m < 0 → v ∈ S → Voa.op D (.inl a) m v ∈ S) : letterWords D ≤ S := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨l, j, hl, rfl⟩
  induction l with
  | nil => exact h0 j
  | cons x l ih => exact hS _ _ _ (hl x List.mem_cons_self) (ih fun y hy => hl y (List.mem_cons_of_mem _ hy))

section Leading

variable [Algebra ℚ R] {D : LinearOPE R G} (h : IsLie D) (τ : LetterRep D J) {kind : G → ℕ} {B : ℕ}

/-- The numbers of the blocks, where the letters form an additional block. -/
private abbrev kindL (kind : G → ℕ) (B : ℕ) : G ⊕ J → ℕ := Sum.elim kind fun _ => B

/-- The words with one letter at the end are stable under the reductions, if the letters come last in the order. -/
private theorem stable_letterWords [LinearOrder (Letter (G ⊕ J))] (hB : ∀ a, kind a < B)
    (hm : ∀ x y : Letter (G ⊕ J), (ofLex x).1 < 0 → (ofLex y).1 < 0 → x ≤ y →
      kindL (J := J) kind B (ofLex x).2 ≤ kindL kind B (ofLex y).2) :
    (h.extend τ).modes.rules.Stable fun w => ∃ (u : List (Letter (G ⊕ J))) (j : J),
      (∀ x ∈ u, (ofLex x).1 < 0 ∧ ∃ a, (ofLex x).2 = .inl a) ∧ w = u ++ [letter (.inr j) (-1)] := by
  classical
  rintro p x y q t hr ⟨u, j, hu, e⟩ ht
  rcases List.eq_nil_or_concat q with rfl | ⟨q', z, rfl⟩
  · -- the last pair of the word cannot be reduced
    exfalso
    have e1 : p ++ [x] ++ [y] = u ++ [letter (.inr j) (-1)] := by simpa using e
    obtain ⟨e2, e3⟩ := List.append_inj' e1 rfl
    obtain rfl : y = letter (.inr j) (-1) := by simpa using e3
    obtain ⟨hx, a, ha⟩ := hu x (by rw [← e2]; simp)
    rcases hr with h1 | ⟨h1, -⟩
    · have h2 := hm _ x (by norm_num) hx h1.le
      rw [ha] at h2
      exact absurd h2 (not_le.mpr (hB a))
    · rw [h1] at ha
      exact absurd ha Sum.inr_ne_inl
  · have e1 : p ++ x :: y :: q' ++ [z] = u ++ [letter (.inr j) (-1)] := by simpa using e
    obtain ⟨rfl, e3⟩ := List.append_inj' e1 rfl
    obtain rfl : z = letter (.inr j) (-1) := by simpa using e3
    refine ⟨p ++ t ++ q', j, fun w hw => ?_, by simp⟩
    obtain ⟨hx, a, ha⟩ := hu x (by simp)
    obtain ⟨hy, b, hb⟩ := hu y (by simp)
    rcases List.mem_append.mp hw with hw | hw
    · rcases List.mem_append.mp hw with hw | hw
      · exact hu w (by simp [hw])
      · rcases (h.extend τ).modes.mem_support_reduct ht with ⟨rfl, -⟩ | ⟨c, hc, rfl⟩ | ⟨rfl, -⟩
        · rcases List.mem_cons.mp hw with rfl | hw
          · exact ⟨hy, b, hb⟩
          · rw [List.mem_singleton.mp hw]; exact ⟨hx, a, ha⟩
        · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc)
          rw [List.mem_singleton.mp hw]
          refine ⟨add_neg hx hy, ?_⟩
          rw [ha, hb] at hd
          rcases of_mem_support_extend_lin τ hd with ⟨_, _, -, -, c, -, rfl⟩ | ⟨_, _, h1 | h1, -⟩
          · exact ⟨c, rfl⟩
          · exact absurd h1.2 Sum.inl_ne_inr
          · exact absurd h1.1 Sum.inl_ne_inr
        · exact absurd hw List.not_mem_nil
    · exact hu w (by simp [hw])

omit [Algebra ℚ R] in
/-- A list of creation operators of the fields of `D`, as a list of letters. -/
private theorem exists_eq_map {u : List (Letter (G ⊕ J))}
    (hu : ∀ x ∈ u, (ofLex x).1 < 0 ∧ ∃ a, (ofLex x).2 = .inl a) : ∃ l : List (G × ℤ), (∀ x ∈ l, x.2 < 0) ∧
      (u.map fun x => ((ofLex x).2, (ofLex x).1)) = l.map fun x => ((.inl x.1 : G ⊕ J), x.2) := by
  induction u with
  | nil => exact ⟨[], fun x hx => absurd hx List.not_mem_nil, rfl⟩
  | cons y u ih =>
    obtain ⟨l, h1, h2⟩ := ih fun x hx => hu x (List.mem_cons_of_mem _ hx)
    obtain ⟨hy, a, ha⟩ := hu y List.mem_cons_self
    exact ⟨(a, (ofLex y).1) :: l, List.forall_mem_cons.mpr ⟨hy, h1⟩, by rw [List.map_cons, List.map_cons, h2, ha]⟩

variable {τ} {Λ : (D.extend τ).Voa →ₗ[R] (commOPE R (D.extend τ).par).Voa}

include h in
/-- **The leading part of a vector of the Weyl module** is a combination of words with one letter in the mode `-1` at
the end, if the letters form the last block. -/
theorem IsLeading.apply_mem_letterWords (hΛ : IsLeading (Sum.elim kind fun _ => B) id Λ) (hB0 : B ≠ 0)
    (hB : ∀ a, kind a < B) {v : (D.extend τ).Voa} (hv : v ∈ weyl τ) :
    Λ v ∈ letterWords (commOPE R (D.extend τ).par) := by
  classical
  have h' := h.extend τ
  -- an order of the creation operators for which the letters come last
  obtain ⟨_, _, ho⟩ := exists_creationFirst fun x : Letter (G ⊕ J) => kindL (J := J) kind B (ofLex x).2
  have hm : ∀ x y : Letter (G ⊕ J), (ofLex x).1 < 0 → (ofLex y).1 < 0 → x ≤ y →
      kindL (J := J) kind B (ofLex x).2 ≤ kindL kind B (ofLex y).2 := fun x y hx hy hxy =>
    not_lt.mp fun h => not_lt.mpr hxy (ho y x hy hx h)
  refine (Submodule.span_le (p := (letterWords (commOPE R (D.extend τ).par)).comap Λ)).mpr ?_ hv
  rintro _ ⟨l, j, hl, rfl⟩
  have h1 := h'.modes.rules.mem_span_of_good (lword_good h') (stable_letterWords h τ hB hm)
    ((l.map fun x => letter (.inl x.1) x.2) ++ [letter (.inr j) (-1)])
    ⟨l.map fun x => letter (.inl x.1) x.2, j, fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact ⟨hl y hy, y.1, rfl⟩, rfl⟩
  have e : Voa.word (D.extend τ) ((l.map fun x => (.inl x.1, x.2)) ++ [(.inr j, -1)]) =
      lword _ ((l.map fun x => letter (.inl x.1) x.2) ++ [letter (.inr j) (-1)]) := by
    rw [word_eq_lword, List.map_append, List.map_map]; rfl
  rw [e]
  refine (Submodule.span_le (p := (letterWords (commOPE R (D.extend τ).par)).comap Λ)).mpr ?_ h1
  rintro _ ⟨_, ⟨⟨u, i, hu, rfl⟩, hn⟩, rfl⟩
  change Λ (lword _ _) ∈ letterWords (commOPE R (D.extend τ).par)
  -- the letters of an ordered word are in weakly increasing order
  have hs : (u ++ [letter (Sum.inr i : G ⊕ J) (-1)]).Pairwise (· ≤ ·) := List.isChain_iff_pairwise.mp
    (((isNormal_iff h' _).mp hn).imp fun _ _ h1 => not_lt.mp fun h2 => h1 (Or.inl h2))
  have hneg : ∀ x ∈ u ++ [letter (Sum.inr i : G ⊕ J) (-1)], (ofLex x).1 < 0 := fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · exact (hu x hx).1
    · rw [List.mem_singleton.mp hx]; norm_num
  by_cases hk : ∀ x ∈ u, kindL (J := J) kind B (ofLex x).2 ≠ 0
  · -- a block word
    have h2 : IsBlockWord (Sum.elim kind fun _ => B)
        ((u ++ [letter (Sum.inr i : G ⊕ J) (-1)]).map fun x => ((ofLex x).2, (ofLex x).1)) := by
      refine ⟨fun y hy => ?_, ?_⟩
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        refine ⟨hneg x hx, ?_⟩
        rcases List.mem_append.mp hx with hx | hx
        · exact hk x hx
        · rw [List.mem_singleton.mp hx]; exact hB0
      · rw [List.map_map, List.pairwise_map]
        exact hs.imp_of_mem fun hx hy hxy => hm _ _ (hneg _ hx) (hneg _ hy) hxy
    obtain ⟨l', h3, h4⟩ := exists_eq_map hu
    rw [lword_eq_word, hΛ.word _ h2, List.map_id, List.map_append, h4]
    exact Submodule.subset_span ⟨l', i, h3, rfl⟩
  · -- a word with a generator of the block `0`
    push Not at hk
    obtain ⟨x, hx, hx0⟩ := hk
    rcases u with _ | ⟨y, u⟩
    · exact absurd hx List.not_mem_nil
    · have hy : kindL (J := J) kind B (ofLex y).2 = 0 := by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hx0
        · exact Nat.le_zero.mp (hx0 ▸ hm y x (hneg y (by simp)) (hneg x (by simp [hx']))
            ((List.pairwise_cons.mp hs).1 x (by simp [hx'])))
      have h2 : lword (D.extend τ) (y :: u ++ [letter (.inr i) (-1)]) ∈ LinearMap.ker Λ := by
        rw [hΛ.ker]
        exact Submodule.subset_span ⟨(ofLex y).2, (ofLex y).1, lword _ (u ++ [letter (.inr i) (-1)]), hy,
          hneg y (by simp), rfl⟩
      rw [LinearMap.mem_ker.mp h2]
      exact zero_mem _

omit [Algebra ℚ R] in
/-- **The leading part commutes with the operators that count integral degrees** of the modes. The degree `δ a m` of the
mode `a₍ₘ₎` is given for the generators of `D`, and the same numbers are used for the polynomials. It is assumed that
they are compatible with the commutation relations in both algebras. -/
theorem IsLeading.degOp_apply {G : Type*} {D : LinearOPE R G} {kind : G → ℕ} {Λ : D.Voa →ₗ[R] (commOPE R D.par).Voa}
    (hΛ : IsLeading kind id Λ) {δ : G → ℤ → ℤ} (h : ModeAlg.IsDegree R D fun a m => (δ a m : R))
    (h' : ModeAlg.IsDegree R (commOPE R D.par) fun a m => (δ a m : R)) (v : D.Voa) :
    Λ (degOp h v) = degOp h' (Λ v) := by
  have h0 : ∀ v ∈ blockZero D kind, Λ v = 0 := fun v hv => (hΛ.ker ▸ hv : v ∈ LinearMap.ker Λ)
  have h1 : LinearMap.eqLocus (Λ ∘ₗ degOp h) (degOp h' ∘ₗ Λ) = ⊤ := by
    rw [eq_top_iff, ← hΛ.span]
    refine sup_le (fun v hv => ?_) (Submodule.span_le.mpr ?_)
    · change Λ (degOp h v) = degOp h' (Λ v)
      rw [h0 v hv, map_zero]
      refine h0 _ ((Submodule.span_le (p := (blockZero D kind).comap (degOp h))).mpr ?_ hv)
      rintro _ ⟨a, m, u, ha, hm, rfl⟩
      change degOp h (Voa.op D a m u) ∈ blockZero D kind
      rw [degOp_op]
      exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, m, u, ha, hm, rfl⟩))
        (Submodule.subset_span ⟨a, m, _, ha, hm, rfl⟩)
    · rintro _ ⟨l, hl, rfl⟩
      change Λ (degOp h (Voa.word D l)) = degOp h' (Λ (Voa.word D l))
      rw [degOp_word, map_smul, hΛ.word l hl, List.map_id, degOp_word]
  exact LinearMap.mem_eqLocus.mp (h1 ▸ Submodule.mem_top)

end Leading

end W1Infinity.BRST.LinearOPE
