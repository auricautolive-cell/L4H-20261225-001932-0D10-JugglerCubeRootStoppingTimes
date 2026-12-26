import Juggler.Descent

namespace Juggler.Block089

private theorem checked1 : oddBlock 11 729089 = true := by decide +kernel
private theorem checked2 : oddBlock 11 731137 = true := by decide +kernel
private theorem checked3 : oddBlock 11 733185 = true := by decide +kernel
private theorem checked4 : oddBlock 11 735233 = true := by decide +kernel

theorem covered (i : Nat) (lo : 729089 ≤ i) (hi : i < 737281) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 733185
  ·
    by_cases cut1_2 : i < 731137
    ·
      exact oddBlockSound 11 729089 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 731137 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 735233
    ·
      exact oddBlockSound 11 733185 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 735233 checked4 i (by omega) (by omega)

end Juggler.Block089
