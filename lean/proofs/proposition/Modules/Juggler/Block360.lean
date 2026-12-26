import Juggler.Descent

namespace Juggler.Block360

private theorem checked1 : oddBlock 11 2949121 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2951169 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2953217 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2955265 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2949121 ≤ i) (hi : i < 2957313) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2953217
  ·
    by_cases cut1_2 : i < 2951169
    ·
      exact oddBlockSound 11 2949121 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2951169 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2955265
    ·
      exact oddBlockSound 11 2953217 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2955265 checked4 i (by omega) (by omega)

end Juggler.Block360
