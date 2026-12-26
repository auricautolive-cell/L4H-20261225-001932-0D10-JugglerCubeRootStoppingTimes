import Juggler.Descent

namespace Juggler.Block160

private theorem checked1 : oddBlock 11 1310721 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1312769 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1314817 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1316865 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1310721 ≤ i) (hi : i < 1318913) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1314817
  ·
    by_cases cut1_2 : i < 1312769
    ·
      exact oddBlockSound 11 1310721 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1312769 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1316865
    ·
      exact oddBlockSound 11 1314817 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1316865 checked4 i (by omega) (by omega)

end Juggler.Block160
