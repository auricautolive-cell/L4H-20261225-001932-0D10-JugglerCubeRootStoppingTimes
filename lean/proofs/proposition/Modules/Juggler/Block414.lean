import Juggler.Descent

namespace Juggler.Block414

private theorem checked1 : oddBlock 11 3391489 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3393537 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3395585 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3397633 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3391489 ≤ i) (hi : i < 3399681) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3395585
  ·
    by_cases cut1_2 : i < 3393537
    ·
      exact oddBlockSound 11 3391489 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3393537 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3397633
    ·
      exact oddBlockSound 11 3395585 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3397633 checked4 i (by omega) (by omega)

end Juggler.Block414
