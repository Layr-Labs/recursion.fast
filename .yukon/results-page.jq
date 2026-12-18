# Apply to a Yukon Studio page import document, including additional tracks.
def track_name:
  (.participation.benchmarkRef // "") | split("/") |
  if length == 3 and .[1] == "recursion-fast" then
    {"final-proof-size": "final", "final": "final", "max-proof-size": "every", "every": "every"}[last]
  else null end;

def configure_results:
  track_name as $track |
  (if $track == "every" then "Maximum proof size" else "Final proof size" end) as $size_label |
  if $track == null then .
  elif .results.kind == "scalar" then
    (if $track == "every" then "max_pi_bytes" else "final_pi_bytes" end) as $size_path |
    .readouts = ([.readouts[]? | select(.source != "record" or (.path != "P_total_s" and .path != $size_path))] + [
      {label: "Prover wall-time", path: "P_total_s", source: "record", unit: "s", precision: 3, showInRows: true},
      {label: $size_label, path: $size_path, source: "record", unit: "B", precision: 0, showInRows: true}
    ])
  elif .results.kind == "pareto" then
    if (.results.objectives | map(.name)) != ["score", "prover_time_s", "proof_size_bytes"] then
      error("Refresh the Pareto track binding from benchmark.json before configuring its objectives")
    else
      .results.objectives |= map(
        if .name == "prover_time_s" then . + {label: "Prover wall-time", unit: "s", precision: 3}
        elif .name == "proof_size_bytes" then . + {label: $size_label, unit: "B", precision: 0}
        else . end)
    end
  else error("Unknown results kind") end;

if any((.presentation, .tracks[]?.presentation); track_name != null) then
  (if has("presentation") then .presentation |= configure_results else . end) |
  if (.tracks | type) == "array" then
    .tracks |= map(if has("presentation") then .presentation |= configure_results else . end)
  else . end
else error("Expected a Studio page document for recursion-fast/final-proof-size or recursion-fast/max-proof-size (or legacy final/every)") end
