import Juggler.Descent

namespace Juggler.Block025

private theorem checked1 : oddBlock 11 204801 = true := by decide +kernel
private theorem checked2 : oddBlock 11 206849 = true := by decide +kernel
private theorem checked3 : oddBlock 11 208897 = true := by decide +kernel
private theorem checked4 : oddBlock 11 210945 = true := by decide +kernel

theorem covered (i : Nat) (lo : 204801 ≤ i) (hi : i < 212993) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 208897
  ·
    by_cases cut1_2 : i < 206849
    ·
      exact oddBlockSound 11 204801 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 206849 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 210945
    ·
      exact oddBlockSound 11 208897 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 210945 checked4 i (by omega) (by omega)

end Juggler.Block025
