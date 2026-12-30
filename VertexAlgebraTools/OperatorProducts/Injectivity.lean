module

public import VertexAlgebraTools.OperatorProducts.EvenGenerators
public import VertexAlgebraTools.Constructions.Generators

import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Injective homomorphisms from vertex algebras that are given by operator products

Let `D` be a list of operator products with skew-symmetry and the Jacobi identity (`IsLie D`), over a commutative
`ℚ`-algebra. The vertex superalgebra `Voa D` has a basis of ordered words. This gives two criteria for the injectivity
of a homomorphism.

* `injective_of_gen`: a homomorphism `Voa D₁ → Voa D` that maps the generators to different generators is injective. So
  a part of the generators that is closed under the operator products generates the vertex algebra of the shorter list.
* `injective_of_words`: let the generators be even. A homomorphism from `Voa D` to any vertex algebra is injective if
  words with different multisets of letters in the images of the generators and their derivatives are linearly
  independent.
* `allWords_voaGen`, `vertexClosure_voaGen`: the words in the generators and their derivatives span `Voa D`, and the
  generators generate it as a vertex algebra. Many other statements have one of these two properties as a hypothesis.
* `exists_basis_modeWord`: for even generators there is a basis of words in the generators and their derivatives, one
  word for every finite multiset of letters.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra LinearOPE

section Injective

variable {R G G₁ : Type*} [CommRing R] [Algebra ℚ R] {D : LinearOPE R G} {D₁ : LinearOPE R G₁}

/-- The generators are not zero, if `D` satisfies skew-symmetry and the Jacobi identity. -/
theorem gen_ne_zero [Nontrivial R] (h : IsLie D) (a : G) : Voa.gen D a ≠ 0 := by
  let _ : LinearOrder G := WellOrderingRel.isWellOrder.linearOrder
  exact (linearIndependent_normalWord h).ne_zero
    ⟨[letter a (-1)], by simp, (isNormal_iff h _).mpr (List.IsChain.singleton _)⟩

/-- **Injective maps of the generators give injective homomorphisms.** Let the lists of operator products `D₁` and `D`
satisfy skew-symmetry and the Jacobi identity. If a homomorphism `Voa D₁ → Voa D` maps every generator `a` to a
generator `j(a)`, and if `j` is injective, then the homomorphism is injective. The reason is that it maps ordered words
to ordered words, for suitable orders of the generators. -/
theorem injective_of_gen (h : IsLie D) (h₁ : IsLie D₁) {j : G₁ → G} (hj : Function.Injective j)
    {f : VertexAlgHom R D₁.Voa D.Voa} (hf : ∀ a, f (Voa.gen D₁ a) = Voa.gen D (j a)) : Function.Injective f := by
  nontriviality D₁.Voa
  have : Nontrivial R := Module.nontrivial R D₁.Voa
  -- the homomorphism preserves the parity, and the generators are not zero
  have hpar : ∀ a, D.par (j a) = D₁.par a := fun a => by
    by_contra hne
    have h1 := f.map_proj (D₁.par a) (Voa.gen D₁ a)
    rw [Voa.gen_homog, hf, proj_eq_zero_of_homog (Ne.symm hne) (Voa.gen_homog D (j a))] at h1
    exact gen_ne_zero h (j a) h1
  -- an order of the generators of `D`, and the induced order of the generators of `D₁`
  let _ : LinearOrder G := WellOrderingRel.isWellOrder.linearOrder
  let _ : LinearOrder G₁ := LinearOrder.lift' j hj
  -- the map of the letters
  let e : Letter G₁ → Letter G := fun x => letter (j (ofLex x).2) (ofLex x).1
  have he : Function.Injective e := fun x y hxy =>
    Prod.ext (congrArg (fun z => (ofLex z).1) hxy) (hj (congrArg (fun z => (ofLex z).2) hxy))
  have he' (x y : Letter G₁) : e x < e y ↔ x < y := by
    rw [Prod.Lex.lt_iff, Prod.Lex.lt_iff]
    rfl
  have h1 (l : List (Letter G₁)) : f (lword D₁ l) = lword D (l.map e) := by
    rw [lword_eq_word, Voa.hom_word hf, lword_eq_word, List.map_map, List.map_map]
    rfl
  -- it maps the ordered words, which are a basis, to different ordered words
  have h2 (l : NormalWord h₁) : (∀ x ∈ l.1.map e, (ofLex x).1 < 0) ∧ IsNormal h (l.1.map e) := by
    refine ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact l.2.1 y hy
    · rw [isNormal_iff, List.isChain_map]
      refine ((isNormal_iff h₁ l.1).mp l.2.2).imp fun x y hxy => ?_
      rw [he', he.eq_iff, show D.par (ofLex (e x)).2 = D₁.par (ofLex x).2 from hpar _]
      exact hxy
  refine LinearMap.injective_of_linearIndependent (f := f.toLinearMap) (top_le_iff.mp (span_normalWord h₁)) ?_
  rw [show (f.toLinearMap ∘ fun l : NormalWord h₁ => lword D₁ l.1) =
    (fun l : NormalWord h => lword D l.1) ∘ fun l => ⟨l.1.map e, h2 l⟩ from funext fun l => h1 l.1]
  exact (linearIndependent_normalWord h).comp _ fun l l' hl =>
    Subtype.ext (List.map_injective_iff.mpr he (congrArg (fun y => y.1) hl))

end Injective

universe v

/-! ### Words in the generators -/

section Basis

variable {R : Type*} [CommRing R] [Algebra ℚ R] {G : Type v} {D : LinearOPE R G} [IsEven D]

/-- The words in the generators of `Voa D` and their derivatives span `Voa D`. -/
theorem allWords_voaGen : allWords R (Voa.gen D) = ⊤ :=
  Voa.eq_top_of_creation_mem D (vac_mem_allWords _) fun a m v hm hv => by
    obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = -1 - (r : ℤ) := ⟨(-1 - m).toNat, by omega⟩
    rw [← Voa.prod_gen]; exact creation_mem_allWords a r hv

/-- The generators of `Voa D` generate it as a vertex algebra. -/
theorem vertexClosure_voaGen : vertexClosure R (Set.range (Voa.gen D)) = ⊤ :=
  Voa.eq_top_of_creation_mem D vac_mem_vertexClosure fun a m v _ hv => by
    rw [← Voa.prod_gen]; exact prod_mem_vertexClosure _ _ _ (subset_vertexClosure ⟨a, rfl⟩) hv

/-- **The Poincaré-Birkhoff-Witt basis in creation words.** Let the operator products `D` of even generators satisfy
skew-symmetry and the Jacobi identity. Then `Voa D` has a basis of words in the generators and their derivatives, one
word for every finite multiset of letters. -/
theorem exists_basis_modeWord (hD : IsLie D) :
    ∃ (ord : Multiset (G × ℕ) → List (G × ℕ)) (b : Module.Basis (Multiset (G × ℕ)) R D.Voa),
      (∀ m, (ord m : Multiset (G × ℕ)) = m) ∧ ∀ m, b m = modeWord R (Voa.gen D) (ord m) := by
  let _ : LinearOrder G := WellOrderingRel.isWellOrder.linearOrder
  -- the letter `a₍₋₁₋ᵣ₎` as the pair `(a, r)`
  let t : Letter G → G × ℕ := fun x => ((ofLex x).2, (-1 - (ofLex x).1).toNat)
  let s : G × ℕ → Letter G := fun p => letter p.1 (-1 - (p.2 : ℤ))
  have ht' : ∀ x : Letter G, (ofLex x).1 < 0 → -1 - ((t x).2 : ℤ) = (ofLex x).1 := fun x hx => by
    change -1 - (((-1 - (ofLex x).1).toNat : ℕ) : ℤ) = _
    omega
  have ht : ∀ x : Letter G, (ofLex x).1 < 0 → s (t x) = x := fun x hx => congrArg (letter (ofLex x).2) (ht' x hx)
  have hs : ∀ p, t (s p) = p := fun p => Prod.ext rfl (by
    change (-1 - (-1 - (p.2 : ℤ))).toNat = p.2; omega)
  have hw : ∀ l : List (Letter G), (∀ x ∈ l, (ofLex x).1 < 0) → lword D l = modeWord R (Voa.gen D) (l.map t) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.map_cons, modeWord_cons, ← ih fun y hy => hl y (List.mem_cons_of_mem _ hy), Voa.prod_gen,
        ht' x (hl x List.mem_cons_self)]
      rfl
  -- an ordered word is the same as a multiset of letters
  have hb : Function.Bijective fun l : NormalWord hD => ((l.1.map t : List (G × ℕ)) : Multiset (G × ℕ)) := by
    refine ⟨fun l l' h => ?_, fun m => ?_⟩
    · have h1 := (Multiset.coe_eq_coe.mp h).map s
      have h2 : ∀ l : NormalWord hD, (l.1.map t).map s = l.1 := fun l => by
        rw [List.map_map]
        exact (List.map_congr_left fun x hx => ht x (l.2.1 x hx)).trans (List.map_id _)
      have h3 : ∀ l : NormalWord hD, l.1.Pairwise (· ≤ ·) := fun l =>
        List.isChain_iff_pairwise.mp (((isNormal_iff hD l.1).mp l.2.2).imp fun _ _ h =>
          not_lt.mp fun h' => h (Or.inl h'))
      rw [h2, h2] at h1
      exact Subtype.ext (h1.eq_of_pairwise' (h3 l) (h3 l'))
    · refine ⟨⟨(m.map s).sort (· ≤ ·), fun x hx => ?_, ?_⟩, ?_⟩
      · obtain ⟨p, -, rfl⟩ := Multiset.mem_map.mp ((Multiset.mem_sort _).mp hx)
        change -1 - (p.2 : ℤ) < 0; omega
      · refine (isNormal_iff hD _).mpr ((Multiset.pairwise_sort (m.map s) (· ≤ ·)).isChain.imp fun x y hxy => ?_)
        rw [IsEven.par_eq]
        exact fun h => h.elim (not_lt.mpr hxy) fun h => absurd h.2 (by decide)
      · change (((m.map s).sort (· ≤ ·)).map t : Multiset _) = m
        rw [← Multiset.map_coe, Multiset.sort_eq, Multiset.map_map]
        exact (Multiset.map_congr rfl fun p _ => hs p).trans (Multiset.map_id _)
  let e := Equiv.ofBijective _ hb
  refine ⟨fun m => (e.symm m).1.map t, (basis hD).reindex e, fun m => e.apply_symm_apply m, fun m => ?_⟩
  rw [Module.Basis.reindex_apply, basis_apply]
  exact hw _ (e.symm m).2.1

/-- **A criterion for injectivity.** Let the operator products `D` of even generators satisfy skew-symmetry and the
Jacobi identity, and let `φ` be a homomorphism from `Voa D` to a vertex algebra. If words with different multisets of
letters in the images of the generators and their derivatives are linearly independent, then `φ` is injective. -/
theorem injective_of_words {W : Type*} [AddCommGroup W] [Module R W] [VertexAlgebra R W] (hD : IsLie D)
    (φ : VertexAlgHom R D.Voa W) (h : ∀ (κ : Type v) (l : κ → List (G × ℕ)),
      Function.Injective (fun k => (l k : Multiset (G × ℕ))) →
        LinearIndependent R fun k => modeWord R (fun a => φ (Voa.gen D a)) (l k)) : Function.Injective φ := by
  obtain ⟨l, b, hl, hb⟩ := exists_basis_modeWord hD
  have h1 : ∀ k, φ.toLinearMap (b k) = modeWord R (fun a => φ (Voa.gen D a)) (l k) := fun k => by
    rw [hb]; exact (isVertexHom_of_hom φ).map_modeWord _ _
  have h2 := b.injective_constr_of_linearIndependent (R₂ := R) (v := fun k => φ.toLinearMap (b k))
    (by simpa only [h1] using h _ l fun m m' e => (hl m).symm.trans (e.trans (hl m')))
  rwa [b.constr_self] at h2

end Basis

end VertexAlgebraTools
