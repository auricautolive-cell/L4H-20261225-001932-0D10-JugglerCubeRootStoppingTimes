import Juggler.Descent

namespace Juggler.Block018

private theorem checked1 : oddBlock 11 147457 = true := by decide +kernel
private theorem checked2 : oddBlock 11 149505 = true := by decide +kernel
private theorem checked3 : oddBlock 11 151553 = true := by decide +kernel
private theorem checked4 : oddBlock 11 153601 = true := by decide +kernel

theorem covered (i : Nat) (lo : 147457 ≤ i) (hi : i < 155649) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 151553
  ·
    by_cases cut1_2 : i < 149505
    ·
      exact oddBlockSound 11 147457 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 149505 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 153601
    ·
      exact oddBlockSound 11 151553 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 153601 checked4 i (by omega) (by omega)

end Juggler.Block018
