import Juggler.Descent

namespace Juggler.Block023

private theorem checked1 : oddBlock 11 188417 = true := by decide +kernel
private theorem checked2 : oddBlock 11 190465 = true := by decide +kernel
private theorem checked3 : oddBlock 11 192513 = true := by decide +kernel
private theorem checked4 : oddBlock 11 194561 = true := by decide +kernel

theorem covered (i : Nat) (lo : 188417 ≤ i) (hi : i < 196609) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 192513
  ·
    by_cases cut1_2 : i < 190465
    ·
      exact oddBlockSound 11 188417 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 190465 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 194561
    ·
      exact oddBlockSound 11 192513 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 194561 checked4 i (by omega) (by omega)

end Juggler.Block023
