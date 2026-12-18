# The Sprint 7 image with the Lean of the older Mathlib in place of its own. Both images must
# exist already, and nothing is downloaded.
FROM localhost/consilean-lean:v4.34.0 AS old

FROM localhost/consilean-sprint7:v4.37.1
RUN rm -rf /opt/lean
COPY --from=old /opt/lean /opt/lean
