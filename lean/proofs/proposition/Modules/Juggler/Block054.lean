import Juggler.Descent

namespace Juggler.Block054

private theorem checked1 : oddBlock 11 442369 = true := by decide +kernel
private theorem checked2 : oddBlock 11 444417 = true := by decide +kernel
private theorem checked3 : oddBlock 11 446465 = true := by decide +kernel
private theorem checked4 : oddBlock 11 448513 = true := by decide +kernel

theorem covered (i : Nat) (lo : 442369 ≤ i) (hi : i < 450561) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 446465
  ·
    by_cases cut1_2 : i < 444417
    ·
      exact oddBlockSound 11 442369 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 444417 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 448513
    ·
      exact oddBlockSound 11 446465 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 448513 checked4 i (by omega) (by omega)

end Juggler.Block054
