import Juggler.Descent

namespace Juggler.Block253

private theorem checked1 : oddBlock 11 2072577 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2074625 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2076673 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2078721 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2072577 ≤ i) (hi : i < 2080769) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2076673
  ·
    by_cases cut1_2 : i < 2074625
    ·
      exact oddBlockSound 11 2072577 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2074625 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2078721
    ·
      exact oddBlockSound 11 2076673 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2078721 checked4 i (by omega) (by omega)

end Juggler.Block253
