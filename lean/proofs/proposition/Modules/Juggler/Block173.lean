import Juggler.Descent

namespace Juggler.Block173

private theorem checked1 : oddBlock 11 1417217 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1419265 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1421313 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1423361 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1417217 ≤ i) (hi : i < 1425409) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1421313
  ·
    by_cases cut1_2 : i < 1419265
    ·
      exact oddBlockSound 11 1417217 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1419265 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1423361
    ·
      exact oddBlockSound 11 1421313 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1423361 checked4 i (by omega) (by omega)

end Juggler.Block173
