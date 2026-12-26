import Juggler.Descent

namespace Juggler.Block012

private theorem checked1 : oddBlock 11 98305 = true := by decide +kernel
private theorem checked2 : oddBlock 11 100353 = true := by decide +kernel
private theorem checked3 : oddBlock 11 102401 = true := by decide +kernel
private theorem checked4 : oddBlock 11 104449 = true := by decide +kernel

theorem covered (i : Nat) (lo : 98305 ≤ i) (hi : i < 106497) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 102401
  ·
    by_cases cut1_2 : i < 100353
    ·
      exact oddBlockSound 11 98305 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 100353 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 104449
    ·
      exact oddBlockSound 11 102401 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 104449 checked4 i (by omega) (by omega)

end Juggler.Block012
