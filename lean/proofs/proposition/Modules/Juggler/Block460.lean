import Juggler.Descent

namespace Juggler.Block460

private theorem checked1 : oddBlock 11 3768321 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3770369 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3772417 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3774465 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3768321 ≤ i) (hi : i < 3776513) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3772417
  ·
    by_cases cut1_2 : i < 3770369
    ·
      exact oddBlockSound 11 3768321 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3770369 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3774465
    ·
      exact oddBlockSound 11 3772417 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3774465 checked4 i (by omega) (by omega)

end Juggler.Block460
