module

public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import VertexAlgebraTools.OperatorProducts.EvenGenerators
public import VertexAlgebraTools.Basic.WeightedWords
public import VertexAlgebraTools.Constructions.Generators

/-!
# Injective homomorphisms from vertex algebras that are given by operator products

Let `D` be a list of operator products with skew-symmetry and the Jacobi identity (`IsLie D`), over a commutative
`ℚ`-algebra. The vertex superalgebra `Voa D` has a basis of ordered words. This gives two criteria for the injectivity
of a homomorphism.

* `injective_of_gen`: a homomorphism `Voa D₁ → Voa D` that maps the generators to different generators is injective. So
  a part of the generators that is closed under the operator products generates the vertex algebra of the shorter list.
* `injective_of_oddNodup_words`: a homomorphism from `Voa D` to any vertex superalgebra is injective, if words with
  different multisets of letters and without repeated odd letters (`OddNodup`), in the images of the generators and
  their derivatives, are linearly independent. For even generators this is `injective_of_words`, where all words are
  considered.
* `allWords_voaGen`, `vertexClosure_voaGen`: the words in the generators and their derivatives span `Voa D`, and the
  generators generate it as a vertex algebra. Many other statements have one of these two properties as a hypothesis.
* `exists_basis_oddNodup`: `Voa D` has a basis of words in the generators and their derivatives, one word for every
  finite multiset of letters without repeated odd letters. For even generators these are all finite multisets of
  letters (`exists_basis_modeWord`).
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

variable {R : Type*} [CommRing R] [Algebra ℚ R] {G : Type v} {D : LinearOPE R G}

/-- The words in the generators of `Voa D` and their derivatives span `Voa D`. -/
theorem allWords_voaGen : allWords R (Voa.gen D) = ⊤ :=
  Voa.eq_top_of_creation_mem D (vac_mem_allWords _) fun a m v hm hv => by
    obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = -1 - (r : ℤ) := ⟨(-1 - m).toNat, by omega⟩
    rw [← Voa.prod_gen]; exact creation_mem_allWords a r hv

/-- The generators of `Voa D` generate it as a vertex algebra. -/
theorem vertexClosure_voaGen : vertexClosure R (Set.range (Voa.gen D)) = ⊤ :=
  Voa.eq_top_of_creation_mem D vac_mem_vertexClosure fun a m v _ hv => by
    rw [← Voa.prod_gen]; exact prod_mem_vertexClosure _ _ _ (subset_vertexClosure ⟨a, rfl⟩) hv

/-- **The Poincaré-Birkhoff-Witt basis in creation words.** Let the operator products `D` satisfy skew-symmetry and the
Jacobi identity. Then `Voa D` has a basis of words in the generators and their derivatives, one word for every finite
multiset of letters in which no odd letter is repeated. -/
theorem exists_basis_oddNodup (hD : IsLie D) : ∃ (ord : Multiset (G × ℕ) → List (G × ℕ))
    (b : Module.Basis {m : Multiset (G × ℕ) // OddNodup D.par m} R D.Voa),
      (∀ m, (ord m : Multiset (G × ℕ)) = m) ∧ ∀ m, b m = modeWord R (Voa.gen D) (ord m.1) := by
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
  -- the word with the letters of a multiset, in the order of the letters
  let ord : Multiset (G × ℕ) → List (Letter G) := fun m => (m.map s).sort (· ≤ ·)
  have hord : ∀ m, ((ord m).map t : Multiset (G × ℕ)) = m := fun m => by
    rw [← Multiset.map_coe, Multiset.sort_eq, Multiset.map_map]
    exact (Multiset.map_congr rfl fun p _ => hs p).trans (Multiset.map_id _)
  have hneg : ∀ m, ∀ x ∈ ord m, (ofLex x).1 < 0 := fun m x hx => by
    obtain ⟨p, -, rfl⟩ := Multiset.mem_map.mp ((Multiset.mem_sort _).mp hx)
    change -1 - (p.2 : ℤ) < 0; omega
  have hsort : ∀ m, (ord m).Pairwise (· ≤ ·) := fun m => Multiset.pairwise_sort _ _
  -- a word is normal if and only if its letters are ordered and no odd letter is repeated
  have hn : ∀ l : List (Letter G), (∀ x ∈ l, (ofLex x).1 < 0) → (IsNormal hD l ↔
      l.Pairwise (· ≤ ·) ∧ OddNodup D.par ((l.map t : List (G × ℕ)) : Multiset (G × ℕ))) := fun l hl => by
    let r : Letter G → Letter G → Prop := fun x y => x ≤ y ∧ (x = y → D.par (ofLex x).2 = .even)
    let _ : Trans r r r := ⟨fun h h' => ⟨h.1.trans h'.1, fun e => h.2 (le_antisymm h.1 (e ▸ h'.1))⟩⟩
    rw [isNormal_iff, oddNodup_coe, List.pairwise_map, ← List.pairwise_and_iff]
    refine ⟨fun h => ?_, fun h => h.isChain.imp fun x y h' => ?_⟩
    · have h1 : l.Pairwise r := List.isChain_iff_pairwise.mp (h.imp fun x y h' =>
        ⟨not_lt.mp fun e => h' (.inl e), fun e => by
          cases hx : D.par (ofLex x).2
          · rfl
          · exact absurd (.inr ⟨e, hx⟩) h'⟩)
      exact h1.imp_of_mem fun hx hy h' => ⟨h'.1, fun e => h'.2
        ((ht _ (hl _ hx)).symm.trans ((congrArg s e).trans (ht _ (hl _ hy))))⟩
    · rintro (e | ⟨e, hx⟩)
      · exact not_lt.mpr h'.1 e
      · exact Parity.noConfusion ((h'.2 (congrArg t e)).symm.trans hx)
  let e : NormalWord hD ≃ {m : Multiset (G × ℕ) // OddNodup D.par m} :=
    { toFun := fun l => ⟨((l.1.map t : List (G × ℕ)) : Multiset (G × ℕ)), ((hn l.1 l.2.1).mp l.2.2).2⟩
      invFun := fun m => ⟨ord m.1, hneg m.1, (hn _ (hneg m.1)).mpr ⟨hsort _, by rw [hord]; exact m.2⟩⟩
      left_inv := fun l => by
        have h1 : (ord ((l.1.map t : List (G × ℕ)) : Multiset (G × ℕ)) : Multiset (Letter G)) = l.1 := by
          rw [Multiset.sort_eq, Multiset.map_coe, List.map_map]
          exact congrArg _ ((List.map_congr_left fun x hx => ht x (l.2.1 x hx)).trans (List.map_id _))
        refine Subtype.ext ?_
        change ord ((l.1.map t : List (G × ℕ)) : Multiset (G × ℕ)) = l.1
        exact (Multiset.coe_eq_coe.mp h1).eq_of_pairwise' (hsort _) ((hn l.1 l.2.1).mp l.2.2).1
      right_inv := fun m => Subtype.ext (hord m.1) }
  refine ⟨fun m => (ord m).map t, (basis hD).reindex e, hord, fun m => ?_⟩
  rw [Module.Basis.reindex_apply, basis_apply]
  exact hw _ (hneg m.1)

/-- **The Poincaré-Birkhoff-Witt basis in creation words** for even generators: `Voa D` has a basis of words in the
generators and their derivatives, one word for every finite multiset of letters. -/
theorem exists_basis_modeWord [IsEven D] (hD : IsLie D) :
    ∃ (ord : Multiset (G × ℕ) → List (G × ℕ)) (b : Module.Basis (Multiset (G × ℕ)) R D.Voa),
      (∀ m, (ord m : Multiset (G × ℕ)) = m) ∧ ∀ m, b m = modeWord R (Voa.gen D) (ord m) := by
  obtain ⟨ord, b, hord, hb⟩ := exists_basis_oddNodup hD
  let e := Equiv.subtypeUnivEquiv (p := OddNodup D.par) fun m => oddNodup_of_even fun x _ => IsEven.par_eq x.1
  exact ⟨ord, b.reindex e, hord, fun m => (b.reindex_apply e m).trans (hb _)⟩

/-- **A criterion for injectivity.** Let the operator products `D` satisfy skew-symmetry and the Jacobi identity, and
let `φ` be a homomorphism from `Voa D` to a vertex superalgebra. If words with different multisets of letters and
without repeated odd letters, in the images of the generators and their derivatives, are linearly independent, then `φ`
is injective. -/
theorem injective_of_oddNodup_words {W : Type*} [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W] (hD : IsLie D)
    (φ : VertexAlgHom R D.Voa W) (h : ∀ (κ : Type v) (l : κ → List (G × ℕ)),
      Function.Injective (fun k => (l k : Multiset (G × ℕ))) → (∀ k, OddNodup D.par (l k : Multiset (G × ℕ))) →
        LinearIndependent R fun k => modeWord R (fun a => φ (Voa.gen D a)) (l k)) : Function.Injective φ := by
  obtain ⟨l, b, hl, hb⟩ := exists_basis_oddNodup hD
  have h1 : ∀ k, φ.toLinearMap (b k) = modeWord R (fun a => φ (Voa.gen D a)) (l k.1) := fun k => by
    rw [hb]; exact (isVertexHom_of_hom φ).map_modeWord _ _
  have h2 := h _ (fun k : {m // OddNodup D.par m} => l k.1)
    (fun m m' e => Subtype.ext ((hl m.1).symm.trans (Eq.trans e (hl m'.1)))) fun k => by rw [hl]; exact k.2
  have h3 := b.injective_constr_of_linearIndependent (R₂ := R) (v := fun k => φ.toLinearMap (b k))
    (by simpa only [h1] using h2)
  rwa [b.constr_self] at h3

/-- **A criterion for injectivity** for even generators. Let the operator products `D` satisfy skew-symmetry and the
Jacobi identity, and let `φ` be a homomorphism from `Voa D` to a vertex algebra. If words with different multisets of
letters in the images of the generators and their derivatives are linearly independent, then `φ` is injective. -/
theorem injective_of_words [IsEven D] {W : Type*} [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W] (hD : IsLie D)
    (φ : VertexAlgHom R D.Voa W) (h : ∀ (κ : Type v) (l : κ → List (G × ℕ)),
      Function.Injective (fun k => (l k : Multiset (G × ℕ))) →
        LinearIndependent R fun k => modeWord R (fun a => φ (Voa.gen D a)) (l k)) : Function.Injective φ :=
  injective_of_oddNodup_words hD φ fun κ l hl _ => h κ l hl

end Basis

end VertexAlgebraTools
