module

public import W1Infinity.Character

import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import W1Infinity.Generation

/-!
# Change of strong generators

Let `w₀, w₁, w₂, …` be homogeneous vectors of `W1Inf R ε₁ ε₂ ψ`, `w_s` of weight `s + 1`, such that
the coefficient of the generator `gen s = u_{s+1}` in `w_s` is invertible (`IsGenerating`). Then the
ordered monomials in the derivatives of the `w_s` are again a basis (`generatorBasis`), and the
`w_s` satisfy the same bound on poles as the `u_s`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools W1Infinity.Fock VertexSuperAlgebra

namespace W1Inf

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ : R}

/-- A family of homogeneous vectors that may replace the generators `u_s`. -/
structure IsGenerating (w : ℕ → W1Inf R ε₁ ε₂ ψ) : Prop where
  weight : ∀ s : ℕ, w s ∈ wt R ε₁ ε₂ ψ (s + 1)
  unit : ∀ s, IsUnit ((w s).coeff (Finsupp.single (s, 0) 1))

/-- The weight of a list of letters. -/
def listWt (l : List (ℕ × ℕ)) : ℕ := (l.map fun x => x.1 + x.2 + 1).sum

@[simp] theorem listWt_nil : listWt [] = 0 := rfl

@[simp] theorem listWt_cons (x : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    listWt (x :: l) = x.1 + x.2 + 1 + listWt l := by simp [listWt]

theorem listWt_wMonList (m : WMonomial) : listWt (wMonList m) = wMonWeight m :=
  sum_map_wMonList m fun p => p.1 + p.2 + 1

theorem listDeg_le_listWt (l : List (ℕ × ℕ)) : listDeg (fun s => s + 1) l ≤ listWt l := by
  induction l with
  | nil => simp
  | cons x l ih => rw [listDeg_cons, listWt_cons]; omega

theorem gen_isGenerating : IsGenerating (gen ε₁ ε₂ ψ) :=
  ⟨gen_mem_wt, fun s => by
    rw [gen_eq_basis, coeff_basis, Finsupp.single_eq_same]; exact isUnit_one⟩

section Generating

variable {w : ℕ → W1Inf R ε₁ ε₂ ψ}

theorem modeWord_mem_wt (hw : ∀ s : ℕ, w s ∈ wt R ε₁ ε₂ ψ (s + 1)) (l : List (ℕ × ℕ)) :
    modeWord R w l ∈ wt R ε₁ ε₂ ψ (listWt l) := by
  induction l with
  | nil => rw [modeWord_nil, listWt_nil]; exact vac_mem_wt
  | cons x l ih =>
    rw [modeWord_cons, listWt_cons]
    have h := prod_mem_wt (hw x.1) ih (-1 - (x.2 : ℤ))
    have e : ((x.1 : ℤ) + 1) + (listWt l : ℤ) - (-1 - (x.2 : ℤ)) - 1 =
        ((x.1 + x.2 + 1 + listWt l : ℕ) : ℤ) := by push_cast; ring
    rwa [e] at h

/-- Homogeneous vectors of integral weight either vanish or have natural weight. -/
theorem mem_of_wt_int {M : Submodule R (W1Inf R ε₁ ε₂ ψ)} {d : ℤ} {x : W1Inf R ε₁ ε₂ ψ}
    (hx : x ∈ wt R ε₁ ε₂ ψ d) (h : ∀ n : ℕ, (n : ℤ) = d → x ∈ wt R ε₁ ε₂ ψ n → x ∈ M) : x ∈ M := by
  rcases lt_or_ge d 0 with hd | hd
  · rw [eq_zero_of_wt_neg hd hx]; exact zero_mem _
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hd
    exact h n rfl hx

/-- One step: products with words in lower generators stay in the span `M`. -/
theorem lower_word_mem {M : Submodule R (W1Inf R ε₁ ε₂ ψ)} {d t : ℕ}
    (hC : ∀ t' < t, ∀ (r dz : ℕ) (z : W1Inf R ε₁ ε₂ ψ), z ∈ wt R ε₁ ε₂ ψ dz →
      t' + 1 + r + dz = d → prod (𝕜 := R) (-1 - (r : ℤ)) (gen ε₁ ε₂ ψ t') z ∈ M)
    (l : List (ℕ × ℕ)) : l ≠ [] → (∀ x ∈ l, x.1 < t) → ∀ (k : ℤ), k < 0 → ∀ (dz : ℕ)
      (z : W1Inf R ε₁ ε₂ ψ), z ∈ wt R ε₁ ε₂ ψ dz → (listWt l : ℤ) + dz - k - 1 = d →
      prod (𝕜 := R) k (modeWord R (gen ε₁ ε₂ ψ) l) z ∈ M := by
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons x l ih =>
    intro _ hl k hk dz z hz hd
    obtain ⟨t', r'⟩ := x
    have ht' : t' < t := hl (t', r') List.mem_cons_self
    rw [listWt_cons] at hd
    rw [modeWord_cons, iterate_formula]
    refine finiteSum_mem _ fun j => Submodule.smul_mem _ _ (sub_mem ?_ (Submodule.smul_mem _ _ ?_))
    · -- a creation mode of a lower generator
      have hZ := prod_mem_wt (modeWord_mem_wt (gen_mem_wt (R := R) (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ)) l)
        hz (k + j)
      have e : (-1 : ℤ) - (r' : ℤ) - j = -1 - ((r' + j : ℕ) : ℤ) := by push_cast; ring
      rw [e]
      rcases lt_or_ge ((listWt l : ℤ) + dz - (k + j) - 1) 0 with hneg | hpos
      · rw [eq_zero_of_wt_neg hneg hZ, map_zero]; exact zero_mem _
      · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hpos
        rw [hn] at hZ
        refine hC t' ht' (r' + j) n _ hZ ?_
        push_cast at hd
        omega
    · -- a shorter word
      have hZ := prod_mem_wt (gen_mem_wt (R := R) (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) t') hz (j : ℤ)
      by_cases hnil : l = []
      · rw [hnil, modeWord_nil, vac_prod_ne _ _ (by omega)]; exact zero_mem _
      · rcases lt_or_ge ((t' : ℤ) + 1 + dz - j - 1) 0 with hneg | hpos
        · rw [eq_zero_of_wt_neg hneg hZ, map_zero]; exact zero_mem _
        · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hpos
          rw [hn] at hZ
          refine ih hnil (fun y hy => hl y (List.mem_cons_of_mem _ hy)) _ (by omega) n _ hZ ?_
          push_cast at hd
          omega

/-- `w_s` minus its component along `u_{s+1}` is the sum of its components along the other monomials of the basis. -/
theorem sub_smul_gen_eq (w : ℕ → W1Inf R ε₁ ε₂ ψ) (s : ℕ) :
    w s - (w s).coeff (Finsupp.single (s, 0) 1) • gen ε₁ ε₂ ψ s =
      ∑ m ∈ (w s).coeff.support.erase (Finsupp.single (s, 0) 1), (w s).coeff m • basis m := by
  classical
  have h1 := eq_sum_basis (w s)
  by_cases h : Finsupp.single (s, 0) 1 ∈ (w s).coeff.support
  · have h2 := Finset.sum_erase_add (w s).coeff.support
      (fun m => (w s).coeff m • (basis m : W1Inf R ε₁ ε₂ ψ)) h
    rw [sub_eq_iff_eq_add, gen_eq_basis]
    exact h1.trans h2.symm
  · rw [Finsupp.notMem_support_iff.mp h, zero_smul, sub_zero, Finset.erase_eq_of_notMem h]
    exact h1

/-- Every homogeneous vector is a combination of creation words in the `w_s`. -/
theorem wt_le_allWords (hw : IsGenerating w) (d : ℕ) : wt R ε₁ ε₂ ψ d ≤ allWords R w := by
  classical
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    -- creation modes of the generators, by induction on the spin
    have hC : ∀ t : ℕ, ∀ (r dz : ℕ) (z : W1Inf R ε₁ ε₂ ψ), z ∈ wt R ε₁ ε₂ ψ dz →
        t + 1 + r + dz = d → prod (𝕜 := R) (-1 - (r : ℤ)) (gen ε₁ ε₂ ψ t) z ∈ allWords R w := by
      intro t
      induction t using Nat.strong_induction_on with
      | _ t iht =>
        intro r dz z hz hd
        have hzM : z ∈ allWords R w := ih dz (by omega) hz
        obtain ⟨c, hc⟩ := hw.unit t
        have h1 : prod (𝕜 := R) (-1 - (r : ℤ)) (w t) z ∈ allWords R w :=
          creation_mem_allWords t r hzM
        have h2 : prod (𝕜 := R) (-1 - (r : ℤ))
            (w t - (w t).coeff (Finsupp.single (t, 0) 1) • gen ε₁ ε₂ ψ t) z ∈ allWords R w := by
          rw [sub_smul_gen_eq w, map_sum, LinearMap.sum_apply]
          refine Submodule.sum_mem _ fun m hm => ?_
          rw [map_smul, LinearMap.smul_apply]
          refine Submodule.smul_mem _ _ ?_
          obtain ⟨hne, hsupp⟩ := Finset.mem_erase.mp hm
          have hwm : wMonWeight m = t + 1 := by
            exact_mod_cast hw.weight t m (Finsupp.mem_support_iff.mp hsupp)
          rw [basis_eq_derivWord, derivWord_eq, map_smul, LinearMap.smul_apply]
          refine Submodule.smul_mem _ _ (lower_word_mem (d := d) (t := t) (fun t' ht' => iht t' ht')
            (wMonList m) ?_ (fun x hx => ?_) _ (by omega) dz z hz ?_)
          · intro hnil
            have := listWt_wMonList m
            rw [hnil, listWt_nil] at this
            omega
          · -- the letters are lower
            have h3 : m x ≠ 0 := by
              rw [← count_wMonList]; exact (List.count_pos_iff.mpr hx).ne'
            have h4 := mem_support_wMonWeight_le (Finsupp.mem_support_iff.mpr h3)
            have h5 : 1 * (x.1 + x.2 + 1) ≤ m x * (x.1 + x.2 + 1) :=
              Nat.mul_le_mul_right _ (Nat.pos_of_ne_zero h3)
            by_contra h6
            have h7 : x = (t, 0) := by
              have h8 : x.1 + x.2 + 1 ≤ t + 1 := by omega
              ext <;> simp <;> omega
            exact hne (eq_single_of_weight hwm (h7 ▸ h3))
          · rw [listWt_wMonList, hwm]; push_cast; omega
        rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply] at h2
        have h3 := sub_mem h1 h2
        rw [sub_sub_cancel, ← hc] at h3
        have h4 := Submodule.smul_mem _ ((c⁻¹ : Rˣ) : R) h3
        rwa [smul_smul, Units.inv_mul, one_smul] at h4
    intro x hx
    refine wt_induction (p := fun x => x ∈ allWords R w) (zero_mem _) (fun _ _ => add_mem)
      (fun c _ => Submodule.smul_mem _ c) (fun m hm => ?_) hx
    have hm' : wMonWeight m = d := by exact_mod_cast hm
    rw [basis_eq_derivWord, derivWord_eq]
    refine Submodule.smul_mem _ _ ?_
    have hwt := listWt_wMonList m
    cases hl : wMonList m with
    | nil => rw [modeWord_nil]; exact vac_mem_allWords _
    | cons y l =>
      rw [hl, listWt_cons] at hwt
      rw [modeWord_cons]
      exact hC y.1 y.2 (listWt l) _ (modeWord_mem_wt gen_mem_wt l) (by omega)

/-- The vectors of weight `d` are combinations of words of degree at most `d`. -/
theorem wt_le_wordSpan (hw : IsGenerating w) (d : ℕ) :
    wt R ε₁ ε₂ ψ d ≤ wordSpan R w (fun s => s + 1) d := by
  intro x hx
  have key : ∀ y ∈ allWords R w, wtProj (d : ℤ) y ∈ wordSpan R w (fun s => s + 1) d := by
    intro y hy
    induction hy using Submodule.span_induction with
    | zero => rw [map_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ c hy
    | mem y hy =>
      obtain ⟨l, rfl⟩ := hy
      have h1 := modeWord_mem_wt hw.weight l
      by_cases hl : listWt l = d
      · rw [← hl, wtProj_of_mem h1]
        exact modeWord_mem (listDeg_le_listWt l)
      · rw [wtProj_of_mem_ne (by omega) h1]; exact zero_mem _
  have h := key x (wt_le_allWords hw d hx)
  rwa [wtProj_of_mem hx] at h

/-- The new generators satisfy the pole bound. -/
theorem IsGenerating.poleBound (hw : IsGenerating w) : PoleBound R w fun s => s + 1 := by
  refine ⟨fun s => Nat.succ_pos s, fun s t n => ?_⟩
  refine mem_of_wt_int (prod_mem_wt (hw.weight s) (hw.weight t) (n : ℤ)) fun e he hx => ?_
  exact wordSpan_mono (by omega) (wt_le_wordSpan hw e hx)

theorem allWords_eq_top (hw : IsGenerating w) : allWords R w = ⊤ := by
  have key : ∀ x, x ∈ allWords R w := fun x => by
    induction x using homogeneous_induction with
    | h0 => exact zero_mem _
    | hadd x y hx hy => exact add_mem hx hy
    | hhom d x hx => exact wt_le_allWords hw d hx
  exact top_unique fun x _ => key x

/-! ### The basis -/

/-- The linear map that replaces the generators in the ordered monomials. -/
def replaceGen (w : ℕ → W1Inf R ε₁ ε₂ ψ) : W1Inf R ε₁ ε₂ ψ →ₗ[R] W1Inf R ε₁ ε₂ ψ :=
  basis.constr R fun m => derivWord R w (wMonList m)

theorem replaceGen_basis (w : ℕ → W1Inf R ε₁ ε₂ ψ) (m : WMonomial) :
    replaceGen w (basis m) = derivWord R w (wMonList m) := Module.Basis.constr_basis _ _ _ _

theorem replaceGen_mem_wt (hw : IsGenerating w) {d : ℕ} {x : W1Inf R ε₁ ε₂ ψ}
    (hx : x ∈ wt R ε₁ ε₂ ψ d) : replaceGen w x ∈ wt R ε₁ ε₂ ψ d := by
  refine wt_induction (p := fun x => replaceGen w x ∈ wt R ε₁ ε₂ ψ d) ?_ ?_ ?_ ?_ hx
  · rw [map_zero]; exact zero_mem _
  · intro x y hx hy; rw [map_add]; exact add_mem hx hy
  · intro c x hx; rw [map_smul]; exact Submodule.smul_mem _ c hx
  · intro m hm
    have h := modeWord_mem_wt hw.weight (wMonList m)
    rw [listWt_wMonList, hm] at h
    rw [replaceGen_basis, derivWord_eq]
    exact Submodule.smul_mem _ _ h

theorem replaceGen_surjective (hw : IsGenerating w) : Function.Surjective (replaceGen w) := by
  intro x
  have hx : x ∈ allWords R w := allWords_eq_top hw ▸ Submodule.mem_top
  obtain ⟨d, hd⟩ := exists_wordSpan (fun s => s + 1) hx
  have h := hw.poleBound.wordSpan_le_sorted (fun l => wMonList (monOfList l))
    wMonList_monOfList d hd
  have key : ∀ y ∈ Submodule.span R {x | ∃ l, listDeg (fun s => s + 1) l ≤ d ∧
      x = modeWord R w (wMonList (monOfList l))}, y ∈ LinearMap.range (replaceGen w) := by
    intro y hy
    refine (Submodule.span_le.mpr ?_ : _ ≤ LinearMap.range (replaceGen w)) hy
    rintro _ ⟨l, _, rfl⟩
    rw [modeWord_eq, ← replaceGen_basis]
    exact Submodule.smul_mem _ _ ⟨_, rfl⟩
  exact key x h

/-- An endomorphism preserving weights commutes with each weight projection. -/
theorem wtProj_of_preserves (F : W1Inf R ε₁ ε₂ ψ →ₗ[R] W1Inf R ε₁ ε₂ ψ)
    (hF : ∀ {d : ℕ} {x}, x ∈ wt R ε₁ ε₂ ψ d → F x ∈ wt R ε₁ ε₂ ψ d)
    (d : ℕ) (x : W1Inf R ε₁ ε₂ ψ) : wtProj (d : ℤ) (F x) = F (wtProj (d : ℤ) x) := by
  induction x using homogeneous_induction with
  | h0 => simp only [map_zero]
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hhom e x hx =>
    by_cases h : e = d
    · subst h
      rw [wtProj_of_mem hx, wtProj_of_mem (hF hx)]
    · rw [wtProj_of_mem_ne (by omega) hx, wtProj_of_mem_ne (by omega) (hF hx),
        map_zero]

/-- A surjective endomorphism preserving weights is bijective on every finite weight space. -/
theorem injective_of_preserves (F : W1Inf R ε₁ ε₂ ψ →ₗ[R] W1Inf R ε₁ ε₂ ψ)
    (hF : ∀ {d : ℕ} {x}, x ∈ wt R ε₁ ε₂ ψ d → F x ∈ wt R ε₁ ε₂ ψ d)
    (hs : Function.Surjective F) : Function.Injective F := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  -- on every weight space the map is a surjective endomorphism of a finite module
  have key : ∀ (d : ℕ) (y : W1Inf R ε₁ ε₂ ψ), y ∈ wt R ε₁ ε₂ ψ d → F y = 0 → y = 0 := by
    intro d y hy h0
    have hfin : Module.Finite R (wt R ε₁ ε₂ ψ d) := Module.Finite.of_basis (wtBasis R ε₁ ε₂ ψ d)
    let f : wt R ε₁ ε₂ ψ d →ₗ[R] wt R ε₁ ε₂ ψ d :=
      F.restrict fun z hz => hF hz
    have hf : Function.Surjective f := by
      rintro ⟨z, hz⟩
      obtain ⟨u, hu⟩ := hs z
      refine ⟨⟨wtProj (d : ℤ) u, wtProj_mem _ _⟩, Subtype.ext ?_⟩
      change F (wtProj (d : ℤ) u) = z
      rw [← wtProj_of_preserves F hF, hu, wtProj_of_mem hz]
    have h1 := OrzechProperty.injective_of_surjective_endomorphism f hf
    have h2 : f ⟨y, hy⟩ = f 0 := Subtype.ext (by rw [map_zero]; exact h0)
    exact congrArg Subtype.val (h1 h2)
  obtain ⟨S, _, hS⟩ := wt_decomp x
  rw [hS]
  refine Finset.sum_eq_zero fun d _ => ?_
  rcases lt_or_ge d 0 with hd | hd
  · exact eq_zero_of_wt_neg hd (wtProj_mem d x)
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hd
    refine key n _ (wtProj_mem _ _) ?_
    have h := wtProj_of_preserves F hF n x
    rw [hx, map_zero] at h
    exact h.symm

/-- `replaceGen` commutes with the projections to the weight spaces. -/
theorem wtProj_replaceGen (hw : IsGenerating w) (d : ℕ) (x : W1Inf R ε₁ ε₂ ψ) :
    wtProj (d : ℤ) (replaceGen w x) = replaceGen w (wtProj (d : ℤ) x) :=
  wtProj_of_preserves _ (fun hx => replaceGen_mem_wt hw hx) d x

/-- Ordered replacement preserves independence because it preserves weight and is onto in each finite weight. -/
theorem replaceGen_injective (hw : IsGenerating w) : Function.Injective (replaceGen w) :=
  injective_of_preserves _ (fun hx => replaceGen_mem_wt hw hx) (replaceGen_surjective hw)

/-- **The basis of ordered monomials in the new generators.** -/
def generatorBasis (hw : IsGenerating w) : Module.Basis WMonomial R (W1Inf R ε₁ ε₂ ψ) :=
  basis.map (LinearEquiv.ofBijective (replaceGen w)
    ⟨replaceGen_injective hw, replaceGen_surjective hw⟩)

theorem generatorBasis_apply (hw : IsGenerating w) (m : WMonomial) :
    generatorBasis hw m = derivWord R w (wMonList m) := by
  rw [generatorBasis, Module.Basis.map_apply]
  exact replaceGen_basis w m

end Generating

end W1Inf

end W1Infinity
