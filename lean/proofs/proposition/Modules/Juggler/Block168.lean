import Juggler.Descent

namespace Juggler.Block168

private theorem checked1 : oddBlock 11 1376257 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1378305 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1380353 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1382401 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1376257 ≤ i) (hi : i < 1384449) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1380353
  ·
    by_cases cut1_2 : i < 1378305
    ·
      exact oddBlockSound 11 1376257 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1378305 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1382401
    ·
      exact oddBlockSound 11 1380353 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1382401 checked4 i (by omega) (by omega)

end Juggler.Block168
