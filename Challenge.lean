module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section
set_option maxSynthPendingDepth 3

namespace Mathoverflow512531

universe u v

def IsNumericalSemigroup (S : Set ℕ) : Prop :=
  0 ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) ∧ Sᶜ.Finite

def IsOrdinaryNumericalSemigroup (S : Set ℕ) : Prop :=
  ∃ c : ℕ, 1 ≤ c ∧ S = {0} ∪ {m : ℕ | c ≤ m}

noncomputable abbrev polyGrading (k : Type u) [CommRing k] (n : ℕ) :
    ℕ → Submodule k (MvPolynomial (Fin (n + 1)) k) :=
  MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k

open AlgebraicGeometry in
noncomputable def projectiveSpace (k : Type u) [CommRing k] (n : ℕ) : Scheme.{u} :=
  @Proj _ _ _ _ _ (polyGrading k n) MvPolynomial.gradedAlgebra

open AlgebraicGeometry CategoryTheory in
noncomputable def projectiveSpaceToSpec (k : Type u) [CommRing k] (n : ℕ) :
    projectiveSpace k n ⟶ Spec (.of k) :=
  let _ : GradedAlgebra (polyGrading k n) := MvPolynomial.gradedAlgebra
  Proj.toSpecZero (polyGrading k n) ≫ Spec.map (CommRingCat.ofHom
    { toFun := fun r => ⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C (Fin (n + 1)) r⟩
      map_one' := Subtype.ext MvPolynomial.C_1
      map_mul' := fun _ _ => Subtype.ext MvPolynomial.C_mul
      map_zero' := Subtype.ext MvPolynomial.C_0
      map_add' := fun _ _ => Subtype.ext MvPolynomial.C_add })

noncomputable abbrev serreSubmonoid (k : Type u) [CommRing k] (n : ℕ)
    (x : projectiveSpace k n) : Submonoid (MvPolynomial (Fin (n + 1)) k) :=
  let _ : GradedAlgebra (polyGrading k n) := MvPolynomial.gradedAlgebra
  @Ideal.primeCompl _ _ x.asHomogeneousIdeal.toIdeal x.isPrime

def IsSerreTwistOneSection (k : Type u) [CommRing k] (n : ℕ) (U : (projectiveSpace k n).Opens)
    (s : ∀ x : U, Localization (serreSubmonoid k n x.1)) : Prop :=
  ∀ x : U, ∃ (V : (projectiveSpace k n).Opens) (_ : x.1 ∈ V) (hVU : V ≤ U) (d : ℕ)
    (r t : MvPolynomial (Fin (n + 1)) k) (ht : ∀ y : V, t ∈ serreSubmonoid k n y.1),
    r.IsHomogeneous (d + 1) ∧ t.IsHomogeneous d ∧
    ∀ y : V, s ⟨y.1, hVU y.2⟩ = Localization.mk r ⟨t, ht y⟩

noncomputable def serreTwistOneAddSubgroup (k : Type u) [CommRing k] (n : ℕ)
    (U : (projectiveSpace k n).Opens) :
    AddSubgroup (∀ x : U, Localization (serreSubmonoid k n x.1)) where
  carrier := {s | IsSerreTwistOneSection k n U s}
  zero_mem' x := ⟨U, x.2, le_rfl, 0, 0, 1, fun y => (serreSubmonoid k n y.1).one_mem,
    MvPolynomial.isHomogeneous_zero (Fin (n + 1)) k 1,
    MvPolynomial.isHomogeneous_one (Fin (n + 1)) k, fun _ => (Localization.mk_zero _).symm⟩
  add_mem' {_ _} ha hb x :=
    let ⟨V₁, hx₁, h₁, d₁, r₁, t₁, ht₁, hr₁, htd₁, he₁⟩ := ha x
    let ⟨V₂, hx₂, _, d₂, r₂, t₂, ht₂, hr₂, htd₂, he₂⟩ := hb x
    ⟨V₁ ⊓ V₂, ⟨hx₁, hx₂⟩, inf_le_left.trans h₁, d₁ + d₂, t₂ * r₁ + t₁ * r₂, t₁ * t₂,
      fun y => (serreSubmonoid k n y.1).mul_mem (ht₁ ⟨y.1, y.2.1⟩) (ht₂ ⟨y.1, y.2.2⟩),
      (add_assoc d₁ d₂ 1 ▸ (add_comm d₂ d₁ ▸ htd₂.mul hr₁ : (t₂ * r₁).IsHomogeneous
        (d₁ + d₂ + 1))).add (add_assoc d₁ d₂ 1 ▸ htd₁.mul hr₂), htd₁.mul htd₂, fun y =>
        let s₁ : serreSubmonoid k n y.1 := ⟨t₁, ht₁ ⟨y.1, y.2.1⟩⟩
        let s₂ : serreSubmonoid k n y.1 := ⟨t₂, ht₂ ⟨y.1, y.2.2⟩⟩
        ((congrArg₂ HAdd.hAdd (he₁ ⟨y.1, y.2.1⟩) (he₂ ⟨y.1, y.2.2⟩)).trans
          (Localization.add_mk r₁ s₁ r₂ s₂)).trans
          (congrArg (fun z => Localization.mk z (s₁ * s₂)) (add_comm _ _))⟩
  neg_mem' {_} ha x :=
    let ⟨V, hx, h, d, r, t, ht, hr, htd, he⟩ := ha x
    ⟨V, hx, h, d, -r, t, ht, hr.neg, htd, fun y => (congrArg Neg.neg (he y)).trans
      (Localization.neg_mk r (⟨t, ht y⟩ : serreSubmonoid k n y.1))⟩

open AlgebraicGeometry CategoryTheory Opposite in
noncomputable def serreTwistOneAbPresheaf (k : Type u) [CommRing k] (n : ℕ) :
    (projectiveSpace k n).Opensᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U := AddCommGrpCat.of (serreTwistOneAddSubgroup k n U.unop)
  map {U V} i := AddCommGrpCat.ofHom
    { toFun := fun (s : serreTwistOneAddSubgroup k n U.unop) =>
        (⟨fun x => s.1 (i.unop x), fun x =>
          let ⟨W, hxW, _, d, r, t, ht, hr, htd, he⟩ :=
            (s.2 : IsSerreTwistOneSection k n U.unop s.1) (i.unop x)
          ⟨V.unop ⊓ W, ⟨x.2, hxW⟩, inf_le_left, d, r, t, fun y => ht ⟨y.1, y.2.2⟩, hr, htd,
            fun y => he ⟨y.1, y.2.2⟩⟩⟩ : serreTwistOneAddSubgroup k n V.unop)
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  map_id _ := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ => Subtype.ext rfl)
  map_comp _ _ := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ => Subtype.ext rfl)

open AlgebraicGeometry CategoryTheory Opposite in
noncomputable def serreTwistOnePresheaf (k : Type u) [CommRing k] (n : ℕ) :
    (projectiveSpace k n).PresheafOfModules :=
  let _ : GradedAlgebra (polyGrading k n) := MvPolynomial.gradedAlgebra
  let _ (U : (projectiveSpace k n).Opensᵒᵖ) :
      Module ((projectiveSpace k n).ringCatSheaf.obj.obj U)
        ((serreTwistOneAbPresheaf k n).obj U) :=
    { smul := fun (c : Γ(projectiveSpace k n, U.unop))
          (a : serreTwistOneAddSubgroup k n U.unop) =>
        (⟨fun y => HomogeneousLocalization.val (c.1 y) * a.1 y, fun y =>
          Exists.elim (c.2 y) fun V₁ hV₁ => Exists.elim hV₁ fun hx₁ hV₁' =>
          Exists.elim hV₁' fun _ hi₁ => Exists.elim hi₁ fun d₁ hd₁ =>
          Exists.elim hd₁ fun r₁ hr₁' => Exists.elim hr₁' fun t₁ ht₁' =>
          Exists.elim ht₁' fun ht₁ he₁ => Exists.elim (a.2 y) fun V₂ hV₂ =>
          Exists.elim hV₂ fun hx₂ hV₂' => Exists.elim hV₂' fun h₂ hh₂ =>
          Exists.elim hh₂ fun d₂ hd₂ => Exists.elim hd₂ fun r₂ hr₂' =>
          Exists.elim hr₂' fun t₂ ht₂' => Exists.elim ht₂' fun ht₂ hrest =>
          ⟨V₁ ⊓ V₂, ⟨hx₁, hx₂⟩, inf_le_right.trans h₂, d₁ + d₂, r₁.1 * r₂, t₁.1 * t₂,
            fun z => (serreSubmonoid k n z.1).mul_mem (ht₁ ⟨z.1, z.2.1⟩) (ht₂ ⟨z.1, z.2.2⟩),
            add_assoc d₁ d₂ 1 ▸ r₁.2.mul hrest.1, t₁.2.mul hrest.2.1, fun z =>
              let s₁ : serreSubmonoid k n z.1 := ⟨t₁.1, ht₁ ⟨z.1, z.2.1⟩⟩
              let s₂ : serreSubmonoid k n z.1 := ⟨t₂, ht₂ ⟨z.1, z.2.2⟩⟩
              have hc : HomogeneousLocalization.val (c.1 ⟨z.1, h₂ z.2.2⟩) =
                  Localization.mk r₁.1 s₁ :=
                (congrArg HomogeneousLocalization.val (he₁ ⟨z.1, z.2.1⟩)).trans
                  (HomogeneousLocalization.val_mk _)
              (congrArg₂ HMul.hMul hc (hrest.2.2 ⟨z.1, z.2.2⟩)).trans
                (Localization.mk_mul r₁.1 r₂ s₁ s₂)⟩⟩ :
          serreTwistOneAddSubgroup k n U.unop)
      one_smul := fun _ => Subtype.ext (funext fun _ =>
        (congrArg (· * _) HomogeneousLocalization.val_one).trans (one_mul _))
      mul_smul := fun _ _ _ => Subtype.ext (funext fun _ =>
        (congrArg (· * _) (HomogeneousLocalization.val_mul _ _)).trans (mul_assoc _ _ _))
      smul_zero := fun _ => Subtype.ext (funext fun _ => mul_zero _)
      smul_add := fun _ _ _ => Subtype.ext (funext fun _ => mul_add _ _ _)
      add_smul := fun _ _ _ => Subtype.ext (funext fun _ =>
        (congrArg (· * _) (HomogeneousLocalization.val_add _ _)).trans (add_mul _ _ _))
      zero_smul := fun _ => Subtype.ext (funext fun _ =>
        (congrArg (· * _) HomogeneousLocalization.val_zero).trans (zero_mul _)) }
  PresheafOfModules.ofPresheaf (serreTwistOneAbPresheaf k n) (fun _ _ _ _ _ => Subtype.ext rfl)

open AlgebraicGeometry CategoryTheory in
noncomputable def serreTwistOne (k : Type u) [CommRing k] (n : ℕ) :
    (projectiveSpace k n).Modules :=
  (PresheafOfModules.sheafification (𝟙 (projectiveSpace k n).ringCatSheaf.obj)).obj
    (serreTwistOnePresheaf k n)

open AlgebraicGeometry CategoryTheory in
def IsInvertibleSheaf {X : Scheme.{u}} (L : X.Modules) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj L ≅
      SheafOfModules.unit U.toScheme.ringCatSheaf)

open AlgebraicGeometry CategoryTheory in
noncomputable def tensorSheaf {X : Scheme.{u}} (L M : X.Modules) : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
    (PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := X.presheaf) L.val M.val)

open AlgebraicGeometry CategoryTheory in
noncomputable def tensorPower {X : Scheme.{u}} (L : X.Modules) : ℕ → X.Modules
  | 0 => SheafOfModules.unit X.ringCatSheaf
  | m + 1 => tensorSheaf (tensorPower L m) L

open AlgebraicGeometry CategoryTheory in
def IsFinitelyGloballyGenerated {X : Scheme.{u}} (L : X.Modules) : Prop :=
  ∃ (n : ℕ) (s : Fin n → (SheafOfModules.unit X.ringCatSheaf ⟶ L)),
    ∀ x : X, ∃ (i : Fin n) (U : X.Opens), x ∈ U ∧
      IsIso ((Scheme.Modules.restrictFunctor U.ι).map (s i))

open AlgebraicGeometry CategoryTheory in
def IsVeryAmpleOver (k : Type u) [CommRing k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    (L : X.Modules) : Prop :=
  ∃ (n : ℕ) (ι : X ⟶ projectiveSpace k n), ι ≫ projectiveSpaceToSpec k n = p ∧
    IsClosedImmersion ι ∧ Nonempty ((Scheme.Modules.pullback ι).obj (serreTwistOne k n) ≅ L)

open AlgebraicGeometry CategoryTheory in
def IsAmpleOver (k : Type u) [CommRing k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    (L : X.Modules) : Prop :=
  IsInvertibleSheaf L ∧ ∃ m : ℕ, 0 < m ∧ IsVeryAmpleOver k p (tensorPower L m)

open AlgebraicGeometry CategoryTheory in
def veryAmpleSemigroup (k : Type u) [CommRing k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    (L : X.Modules) : Set ℕ :=
  {0} ∪ {m : ℕ | 0 < m ∧ IsVeryAmpleOver k p (tensorPower L m)}

open AlgebraicGeometry in
def globallyGeneratedSemigroup {X : Scheme.{u}} (L : X.Modules) : Set ℕ :=
  {0} ∪ {m : ℕ | 0 < m ∧ IsFinitelyGloballyGenerated (tensorPower L m)}

open AlgebraicGeometry Opposite in
def effectiveSemigroup {X : Scheme.{u}} (L : X.Modules) : Set ℕ :=
  {0} ∪ {m : ℕ | 0 < m ∧ ∃ s : ((tensorPower L m).val.obj (op ⊤)), s ≠ 0}

theorem isInvertibleSheaf_serreTwistOne (k : Type u) [CommRing k] (n : ℕ) :
    IsInvertibleSheaf (serreTwistOne k n) := by sorry

open AlgebraicGeometry CategoryTheory in
theorem isInvertibleSheaf_of_isVeryAmpleOver {k : Type u} [CommRing k] {X : Scheme.{u}}
    {p : X ⟶ Spec (.of k)} {L : X.Modules} (hL : IsVeryAmpleOver k p L) : IsInvertibleSheaf L := by
  sorry

open AlgebraicGeometry CategoryTheory in
theorem isVeryAmpleOver_serreTwistOne (k : Type u) [CommRing k] (n : ℕ) :
    IsVeryAmpleOver k (projectiveSpaceToSpec k n) (serreTwistOne k n) := by sorry

theorem isAmpleOver_serreTwistOne (k : Type u) [CommRing k] (n : ℕ) :
    IsAmpleOver k (projectiveSpaceToSpec k n) (serreTwistOne k n) := by sorry

open AlgebraicGeometry CategoryTheory TopologicalSpace in
theorem isFinitelyGloballyGenerated_of_isVeryAmpleOver {k : Type u} [CommRing k] {X : Scheme.{u}}
    {p : X ⟶ Spec (.of k)} {L : X.Modules} (hL : IsVeryAmpleOver k p L) :
    IsFinitelyGloballyGenerated L := by sorry

open AlgebraicGeometry CategoryTheory in
theorem isNumericalSemigroup_veryAmpleSemigroup (k : Type u) [CommRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) {L : X.Modules} (hL : IsAmpleOver k p L) :
    IsNumericalSemigroup (veryAmpleSemigroup k p L) := by sorry

open AlgebraicGeometry CategoryTheory in
theorem veryAmpleSemigroup_subset_globallyGeneratedSemigroup (k : Type u) [CommRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) (L : X.Modules) :
    veryAmpleSemigroup k p L ⊆ globallyGeneratedSemigroup L := by sorry

open AlgebraicGeometry CategoryTheory in
theorem isNumericalSemigroup_globallyGeneratedSemigroup (k : Type u) [CommRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) {L : X.Modules} (hL : IsAmpleOver k p L) :
    IsNumericalSemigroup (globallyGeneratedSemigroup L) := by sorry

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace in
theorem globallyGeneratedSemigroup_subset_effectiveSemigroup {X : Scheme.{u}} [Nonempty X]
    {L : X.Modules} (hL : IsInvertibleSheaf L) :
    globallyGeneratedSemigroup L ⊆ effectiveSemigroup L := by sorry

open AlgebraicGeometry CategoryTheory in
theorem isProper_of_isAmpleOver (k : Type u) [CommRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) {L : X.Modules} (hL : IsAmpleOver k p L) :
    IsProper p := by sorry

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace in
theorem veryAmpleSemigroup_projectiveSpace (k : Type u) [CommRing k] (n : ℕ) :
    veryAmpleSemigroup k (projectiveSpaceToSpec k n) (serreTwistOne k n) = Set.univ := by sorry

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits in
theorem veryAmpleSemigroup_fiberProduct_eq_inter (k : Type u) [Field k]
    {X₁ X₂ : Scheme.{u}} (p₁ : X₁ ⟶ Spec (.of k)) (p₂ : X₂ ⟶ Spec (.of k))
    [IsSeparated p₁] [IsSeparated p₂]
    (σ₁ : Spec (.of k) ⟶ X₁) (hσ₁ : σ₁ ≫ p₁ = 𝟙 (Spec (.of k)))
    (σ₂ : Spec (.of k) ⟶ X₂) (hσ₂ : σ₂ ≫ p₂ = 𝟙 (Spec (.of k)))
    {L₁ : X₁.Modules} {L₂ : X₂.Modules}
    (hL₁ : IsInvertibleSheaf L₁) (hL₂ : IsInvertibleSheaf L₂) :
    veryAmpleSemigroup k (Limits.pullback.fst p₁ p₂ ≫ p₁)
      (tensorSheaf ((Scheme.Modules.pullback (Limits.pullback.fst p₁ p₂)).obj L₁)
        ((Scheme.Modules.pullback (Limits.pullback.snd p₁ p₂)).obj L₂)) =
      veryAmpleSemigroup k p₁ L₁ ∩ veryAmpleSemigroup k p₂ L₂ := by sorry

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace in
theorem veryAmpleSemigroup_product_projectiveSpace (k : Type u) [Field k]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [IsProper p]
    (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ p = 𝟙 (Spec (.of k)))
    {L : X.Modules} (hL : IsAmpleOver k p L) (d : ℕ) :
    let fst := Limits.pullback.fst p (projectiveSpaceToSpec k d)
    let snd := Limits.pullback.snd p (projectiveSpaceToSpec k d)
    let Ld := tensorSheaf ((Scheme.Modules.pullback fst).obj L)
      ((Scheme.Modules.pullback snd).obj (serreTwistOne k d))
    IsIntegral (Limits.pullback p (projectiveSpaceToSpec k d)) ∧ IsProper (fst ≫ p) ∧
      IsAmpleOver k (fst ≫ p) Ld ∧
      veryAmpleSemigroup k (fst ≫ p) Ld = veryAmpleSemigroup k p L := by sorry

open AlgebraicGeometry CategoryTheory in
theorem veryAmpleSemigroup_spec_finite_eq_univ (k : Type u) [Field k]
    (A : Type u) [CommRing A] [Nontrivial A] [Algebra k A] [Module.Finite k A]
    {L : (Spec (.of A)).Modules} (hL : IsInvertibleSheaf L) :
    let p : Spec (.of A) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k A))
    IsAmpleOver k p L ∧ veryAmpleSemigroup k p L = Set.univ := by sorry

open AlgebraicGeometry CategoryTheory in
def pinchSlice (S₁ S₂ : Set ℕ) (a m : ℕ) : Set ℕ :=
  {j : ℕ | j ≤ a * m ∧ j ∈ S₁ ∧ a * m - j ∈ S₂}

open AlgebraicGeometry CategoryTheory in
def IsPinchVeryAmple (S₁ S₂ : Set ℕ) (a m : ℕ) : Prop :=
  a * m ∈ S₁ ∧ a * m ∈ S₂ ∧
  (AddSubmonoid.closure (pinchSlice S₁ S₂ a m) : Set ℕ) = S₁ ∧
  (AddSubmonoid.closure ((fun j => a * m - j) '' pinchSlice S₁ S₂ a m) : Set ℕ) = S₂

noncomputable def semigroupSubalg (k : Type u) [CommRing k] (S : Set ℕ)
    (hS : IsNumericalSemigroup S) :
    Subalgebra k (Polynomial k) where
  carrier := {p : Polynomial k | ∀ s : ℕ, p.coeff s ≠ 0 → s ∈ S}
  zero_mem' _ hs := False.elim (hs (Polynomial.coeff_zero _))
  one_mem' s hs := (eq_or_ne s 0).elim (fun h => h.symm ▸ hS.1) fun h =>
      False.elim (hs (Polynomial.coeff_one.trans (if_neg h)))
  add_mem' {p q} hp hq s hs := Or.elim
      (not_and_or.mp fun h : p.coeff s = 0 ∧ q.coeff s = 0 => hs ((Polynomial.coeff_add p q s).trans
          ((congrArg₂ (· + ·) h.1 h.2).trans (add_zero 0))))
      (hp s) (hq s)
  mul_mem' {p q} hp hq s hs :=
    let ⟨ab, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((Polynomial.coeff_mul p q s) ▸ hs)
    Finset.mem_antidiagonal.mp hab ▸ hS.2.1 ab.1 (hp ab.1 (left_ne_zero_of_mul hne))
        ab.2 (hq ab.2 (right_ne_zero_of_mul hne))
  algebraMap_mem' r s hs := (eq_or_ne s 0).elim (fun h => h.symm ▸ hS.1) fun h =>
      False.elim (hs ((congrArg (fun f : k →+* Polynomial k => (f r).coeff s)
        Polynomial.algebraMap_eq).trans (Polynomial.coeff_C_of_ne_zero h)))

theorem not_isIntegrallyClosed_semigroupSubalg (k : Type u) [Field k] {S : Set ℕ}
    (hS : IsNumericalSemigroup S) (hne : S ≠ Set.univ) :
    ¬ IsIntegrallyClosed (semigroupSubalg k S hS) := by sorry

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace in
theorem exists_pinchedCurve_family (k : Type u) [Field k] (S₁ S₂ : Set ℕ)
    (hS₁ : IsNumericalSemigroup S₁) (hS₂ : IsNumericalSemigroup S₂) :
    ∃ (X : Scheme.{u}) (_ : IsIntegral X) (p : X ⟶ Spec (.of k)) (_ : IsProper p)
      (σ : Spec (.of k) ⟶ X) (U₂ : X.Opens) (L : ℕ → X.Modules), σ ≫ p = 𝟙 (Spec (.of k)) ∧
      IsAffineOpen U₂ ∧ (U₂ : Set X).Nonempty ∧
      Nonempty (Γ(X, U₂) ≃+* semigroupSubalg k S₂ hS₂) ∧
      (∀ a : ℕ, 0 < a → IsAmpleOver k p (L a)) ∧
      (∀ a b : ℕ, Nonempty (L (a * b) ≅ tensorPower (L a) b)) ∧
      (∀ a : ℕ, 0 < a → effectiveSemigroup (L a) =
          {0} ∪ {m : ℕ | 0 < m ∧ (pinchSlice S₁ S₂ a m).Nonempty}) ∧
      (∀ a : ℕ, 0 < a → globallyGeneratedSemigroup (L a) =
          {0} ∪ {m : ℕ | 0 < m ∧ a * m ∈ S₁ ∧ a * m ∈ S₂}) ∧
      (∀ a : ℕ, 0 < a → veryAmpleSemigroup k p (L a) =
          {0} ∪ {m : ℕ | 0 < m ∧ IsPinchVeryAmple S₁ S₂ a m}) := by sorry

open AlgebraicGeometry CategoryTheory TopologicalSpace in
theorem exists_pinchedCurve_simultaneous_realization (k : Type u) [Field k] (S : Set ℕ)
    (hS : IsNumericalSemigroup S) :
    ∃ (X : Scheme.{u}) (_ : IsIntegral X) (p : X ⟶ Spec (.of k)) (_ : IsProper p)
      (σ : Spec (.of k) ⟶ X) (L : X.Modules), σ ≫ p = 𝟙 (Spec (.of k)) ∧
      IsAmpleOver k p L ∧
      veryAmpleSemigroup k p L = S ∧
      globallyGeneratedSemigroup L = S ∧
      (S ≠ Set.univ → ∃ U : X.Opens, IsAffineOpen U ∧ (U : Set X).Nonempty ∧
        ¬ IsIntegrallyClosed Γ(X, U)) := by sorry

open AlgebraicGeometry CategoryTheory in
theorem realizable_veryAmpleSemigroup_iff (k : Type u) [Field k] (S : Set ℕ) :
    (∃ (X : Scheme.{u}) (_ : IsIntegral X) (p : X ⟶ Spec (.of k)) (_ : IsProper p)
      (L : X.Modules), IsAmpleOver k p L ∧ veryAmpleSemigroup k p L = S) ↔
    IsNumericalSemigroup S := by sorry

open AlgebraicGeometry CategoryTheory in
theorem realizable_simultaneous_semigroup_iff (k : Type u) [Field k] (S : Set ℕ) :
    (∃ (X : Scheme.{u}) (_ : IsIntegral X) (p : X ⟶ Spec (.of k)) (_ : IsProper p)
      (L : X.Modules), IsAmpleOver k p L ∧ veryAmpleSemigroup k p L = S ∧
        globallyGeneratedSemigroup L = S) ↔
    IsNumericalSemigroup S := by sorry

open AlgebraicGeometry CategoryTheory in
theorem realizable_base_field_independent (k₁ : Type u) [Field k₁]
    (k₂ : Type v) [Field k₂] (S : Set ℕ) :
    (∃ (X : Scheme.{u}) (_ : IsIntegral X) (p : X ⟶ Spec (.of k₁)) (_ : IsProper p)
      (L : X.Modules), IsAmpleOver k₁ p L ∧ veryAmpleSemigroup k₁ p L = S) ↔
    (∃ (X : Scheme.{v}) (_ : IsIntegral X) (p : X ⟶ Spec (.of k₂)) (_ : IsProper p)
      (L : X.Modules), IsAmpleOver k₂ p L ∧ veryAmpleSemigroup k₂ p L = S) := by sorry

open AlgebraicGeometry CategoryTheory in
theorem exists_realization_product_projectiveSpace (k : Type u) [Field k] (S : Set ℕ)
    (hS : IsNumericalSemigroup S) (d : ℕ) :
    ∃ (C : Scheme.{u}) (_ : IsIntegral C) (p : C ⟶ Spec (.of k)) (_ : IsProper p)
      (L : C.Modules),
      let fst := Limits.pullback.fst p (projectiveSpaceToSpec k d)
      let snd := Limits.pullback.snd p (projectiveSpaceToSpec k d)
      let Ld := tensorSheaf ((Scheme.Modules.pullback fst).obj L)
        ((Scheme.Modules.pullback snd).obj (serreTwistOne k d))
      IsIntegral (Limits.pullback p (projectiveSpaceToSpec k d)) ∧ IsProper (fst ≫ p) ∧
        IsAmpleOver k (fst ≫ p) Ld ∧
        veryAmpleSemigroup k (fst ≫ p) Ld = S := by sorry

open AlgebraicGeometry CategoryTheory in
theorem cuspidalQuartic_degree_one_semigroups (k : Type u) [Field k] :
    ∃ (X : Scheme.{u}) (_ : IsIntegral X) (p : X ⟶ Spec (.of k)) (_ : IsProper p)
      (L₁ : X.Modules), IsAmpleOver k p L₁ ∧
      veryAmpleSemigroup k p L₁ = {0, 4} ∪ {m : ℕ | 7 ≤ m} ∧
      ¬ IsOrdinaryNumericalSemigroup (veryAmpleSemigroup k p L₁) ∧
      globallyGeneratedSemigroup L₁ = (AddSubmonoid.closure ({3, 4} : Set ℕ) : Set ℕ) ∧
      effectiveSemigroup L₁ = Set.univ := by sorry

open AlgebraicGeometry CategoryTheory in
theorem cuspidalQuartic_positivity_separation (k : Type u) [Field k] :
    (∃ (X : Scheme.{u}) (_ : IsIntegral X) (p : X ⟶ Spec (.of k)) (_ : IsProper p)
      (L₂ : X.Modules), IsAmpleOver k p L₂ ∧
      veryAmpleSemigroup k p L₂ = (AddSubmonoid.closure ({2, 5} : Set ℕ) : Set ℕ) ∧
      globallyGeneratedSemigroup L₂ = {0} ∪ {m : ℕ | 2 ≤ m} ∧
      effectiveSemigroup L₂ = Set.univ) ∧
    (∀ S₁ S₂ : Set ℕ, IsNumericalSemigroup S₁ → IsNumericalSemigroup S₂ →
      {0} ∪ {m : ℕ | 0 < m ∧ IsPinchVeryAmple S₁ S₂ 1 m} ≠
        (AddSubmonoid.closure ({2, 5} : Set ℕ) : Set ℕ)) := by sorry

open AlgebraicGeometry CategoryTheory in
theorem minimal_simultaneous_two_five (k : Type u) [Field k] :
    (∃ (X : Scheme.{u}) (_ : IsIntegral X) (p : X ⟶ Spec (.of k)) (_ : IsProper p)
      (L₅ : X.Modules), IsAmpleOver k p L₅ ∧
      veryAmpleSemigroup k p L₅ = (AddSubmonoid.closure ({2, 5} : Set ℕ) : Set ℕ) ∧
      globallyGeneratedSemigroup L₅ = (AddSubmonoid.closure ({2, 5} : Set ℕ) : Set ℕ)) ∧
    (∀ (S₂ : Set ℕ) (a : ℕ), IsNumericalSemigroup S₂ → 1 ≤ a → a ≤ 4 →
      ¬ ({0} ∪ {m : ℕ | 0 < m ∧ IsPinchVeryAmple Set.univ S₂ a m} =
            (AddSubmonoid.closure ({2, 5} : Set ℕ) : Set ℕ) ∧
          {0} ∪ {m : ℕ | 0 < m ∧ a * m ∈ S₂} =
            (AddSubmonoid.closure ({2, 5} : Set ℕ) : Set ℕ))) := by sorry

structure LatticePolytope (d : ℕ) where
  /-- Generating finite set of lattice points in `Z^d` (containing all vertices of `P`). -/
  pts : Finset (Fin d → ℤ)
  /-- Nonemptiness of the lattice polytope. -/
  nonempty : pts.Nonempty

def LatticePolytope.memQ {d : ℕ} (P : LatticePolytope d) (x : Fin d → ℚ) : Prop :=
  ∃ w : (Fin d → ℤ) → ℚ, (∀ v ∈ P.pts, 0 ≤ w v) ∧ (∑ v ∈ P.pts, w v) = 1 ∧
    ∀ i : Fin d, x i = ∑ v ∈ P.pts, w v * (v i : ℚ)

def LatticePolytope.memDilate {d : ℕ} (P : LatticePolytope d) (m : ℕ) (y : Fin d → ℤ) : Prop :=
  ∃ w : (Fin d → ℤ) → ℚ, (∀ v ∈ P.pts, 0 ≤ w v) ∧ (∑ v ∈ P.pts, w v) = (m : ℚ) ∧
    ∀ i : Fin d, (y i : ℚ) = ∑ v ∈ P.pts, w v * (v i : ℚ)

def LatticePolytope.memCone {d : ℕ} (P : LatticePolytope d) (v y : Fin d → ℤ) : Prop :=
  ∃ w : (Fin d → ℤ) → ℚ, (∀ u ∈ P.pts, 0 ≤ w u) ∧
    ∀ i : Fin d, (y i : ℚ) = ∑ u ∈ P.pts, w u * ((u i - v i : ℤ) : ℚ)

def LatticePolytope.IsVertex {d : ℕ} (P : LatticePolytope d) (v : Fin d → ℤ) : Prop :=
  v ∈ P.pts ∧ ∃ l : Fin d → ℚ, ∀ u ∈ P.pts, u ≠ v →
    (∑ i : Fin d, l i * (v i : ℚ)) < ∑ i : Fin d, l i * (u i : ℚ)

def LatticePolytope.IsFullDim {d : ℕ} (P : LatticePolytope d) : Prop :=
  ∃ v ∈ P.pts, Submodule.span ℚ
    {x : Fin d → ℚ | ∃ u ∈ P.pts, x = fun i => ((u i - v i : ℤ) : ℚ)} = ⊤

def LatticePolytope.IsVeryAmpleDilate {d : ℕ} (P : LatticePolytope d) (m : ℕ) : Prop :=
  ∀ v : Fin d → ℤ, P.IsVertex v → ∀ y : Fin d → ℤ, P.memCone v y →
    y ∈ AddSubmonoid.closure {z : Fin d → ℤ | P.memDilate m (z + m • v)}

def LatticePolytope.IsSmooth {d : ℕ} (P : LatticePolytope d) : Prop :=
  ∀ v : Fin d → ℤ, P.IsVertex v → ∃ B : Fin d → (Fin d → ℤ),
      (∀ j : Fin d, P.memDilate 1 (B j + v)) ∧
      ∀ y : Fin d → ℤ, P.memCone v y → ∃ c : Fin d → ℕ, y = ∑ j : Fin d, c j • B j

def polytopeVeryAmpleSemigroup {d : ℕ} (P : LatticePolytope d) : Set ℕ :=
  {0} ∪ {m : ℕ | 0 < m ∧ P.IsVeryAmpleDilate m}

theorem isVeryAmpleDilate_mono {d : ℕ} (P : LatticePolytope d) {m₁ m₂ : ℕ}
    (hm : m₁ ≤ m₂) (hva : P.IsVeryAmpleDilate m₁) :
    P.IsVeryAmpleDilate m₂ := by sorry

theorem isVeryAmpleDilate_of_ge {d : ℕ} (P : LatticePolytope d) {m : ℕ}
    (hm : max 1 (d - 1) ≤ m) :
    P.IsVeryAmpleDilate m := by sorry

theorem polytopeVeryAmpleSemigroup_eq_univ_of_le_two {d : ℕ} (hd : d ≤ 2)
    (P : LatticePolytope d) :
    polytopeVeryAmpleSemigroup P = Set.univ := by sorry

theorem polytopeVeryAmpleSemigroup_eq_univ_of_isSmooth {d : ℕ} (P : LatticePolytope d)
    (hsm : P.IsSmooth) :
    polytopeVeryAmpleSemigroup P = Set.univ := by sorry

theorem exists_ordinary_threshold_polytope {d : ℕ} (P : LatticePolytope d) :
    ∃ c : ℕ, 1 ≤ c ∧ c ≤ max 1 (d - 1) ∧ polytopeVeryAmpleSemigroup P = {0} ∪ {m : ℕ | c ≤ m} := by
  sorry

def unitLatticeSimplex (d : ℕ) : LatticePolytope d where
  pts := insert 0 (Finset.univ.image fun j : Fin d => fun i : Fin d => if i = j then 1 else 0)
  nonempty := ⟨0, Finset.mem_insert_self 0 _⟩

def terminalLatticeSimplex (d c : ℕ) : LatticePolytope d where
  pts := insert 0 (insert
    (fun i : Fin d => if i.1 + 1 = d then (c : ℤ) else if i.1 < c then 1 else 0)
    ((Finset.univ.filter (fun j : Fin d => j.1 + 1 < d)).image
      fun j : Fin d => fun i : Fin d => if i = j then 1 else 0))
  nonempty := ⟨0, Finset.mem_insert_self 0 _⟩

theorem polytopeVeryAmpleSemigroup_terminalLatticeSimplex {d c : ℕ}
    (hc : 2 ≤ c) (hcd : c + 1 ≤ d) :
    (terminalLatticeSimplex d c).IsFullDim ∧
      polytopeVeryAmpleSemigroup (terminalLatticeSimplex d c) = {0} ∪ {m : ℕ | c ≤ m} := by sorry

theorem realizable_normalToricSemigroup_dim_iff (d : ℕ) (S : Set ℕ) :
    (∃ P : LatticePolytope d, P.IsFullDim ∧ polytopeVeryAmpleSemigroup P = S) ↔
      ∃ c : ℕ, 1 ≤ c ∧ c ≤ max 1 (d - 1) ∧ S = {0} ∪ {m : ℕ | c ≤ m} := by sorry

theorem realizable_normalToricSemigroup_iff (S : Set ℕ) :
    (∃ (d : ℕ) (P : LatticePolytope d), P.IsFullDim ∧ polytopeVeryAmpleSemigroup P = S) ↔
      ∃ c : ℕ, 1 ≤ c ∧ S = {0} ∪ {m : ℕ | c ≤ m} := by sorry

open AlgebraicGeometry CategoryTheory in
theorem normal_vs_nonnormal_toric_dichotomy (k : Type u) [Field k] :
    (∀ S : Set ℕ, (∃ (d : ℕ) (P : LatticePolytope d), 1 ≤ d ∧ P.IsFullDim ∧
        polytopeVeryAmpleSemigroup P = S) ↔
      IsOrdinaryNumericalSemigroup S) ∧
    (∀ S : Set ℕ, (∃ (X : Scheme.{u}) (_ : IsIntegral X) (p : X ⟶ Spec (.of k)) (_ : IsProper p)
        (L : X.Modules), IsAmpleOver k p L ∧ veryAmpleSemigroup k p L = S) ↔
      IsNumericalSemigroup S) ∧
    (IsNumericalSemigroup (AddSubmonoid.closure ({2, 5} : Set ℕ) : Set ℕ) ∧
      ¬ IsOrdinaryNumericalSemigroup (AddSubmonoid.closure ({2, 5} : Set ℕ) : Set ℕ)) := by sorry

end Mathoverflow512531

end
