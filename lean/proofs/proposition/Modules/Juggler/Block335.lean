import Juggler.Descent

namespace Juggler.Block335

private theorem checked1 : oddBlock 11 2744321 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2746369 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2748417 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2750465 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2744321 ≤ i) (hi : i < 2752513) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2748417
  ·
    by_cases cut1_2 : i < 2746369
    ·
      exact oddBlockSound 11 2744321 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2746369 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2750465
    ·
      exact oddBlockSound 11 2748417 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2750465 checked4 i (by omega) (by omega)

end Juggler.Block335
