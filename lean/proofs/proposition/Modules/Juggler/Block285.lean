import Juggler.Descent

namespace Juggler.Block285

private theorem checked1 : oddBlock 11 2334721 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2336769 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2338817 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2340865 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2334721 ≤ i) (hi : i < 2342913) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2338817
  ·
    by_cases cut1_2 : i < 2336769
    ·
      exact oddBlockSound 11 2334721 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2336769 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2340865
    ·
      exact oddBlockSound 11 2338817 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2340865 checked4 i (by omega) (by omega)

end Juggler.Block285
