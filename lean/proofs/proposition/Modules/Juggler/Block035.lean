import Juggler.Descent

namespace Juggler.Block035

private theorem checked1 : oddBlock 11 286721 = true := by decide +kernel
private theorem checked2 : oddBlock 11 288769 = true := by decide +kernel
private theorem checked3 : oddBlock 11 290817 = true := by decide +kernel
private theorem checked4 : oddBlock 11 292865 = true := by decide +kernel

theorem covered (i : Nat) (lo : 286721 ≤ i) (hi : i < 294913) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 290817
  ·
    by_cases cut1_2 : i < 288769
    ·
      exact oddBlockSound 11 286721 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 288769 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 292865
    ·
      exact oddBlockSound 11 290817 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 292865 checked4 i (by omega) (by omega)

end Juggler.Block035
