module

public import UsersGuide.Releases.Entry

open Verso.Genre Manual InlineLean UsersGuide.Releases

set_option linter.verso.manual.headerTags false

release_note
  version := ⟨4, 37, 0⟩
  breaking := false
  tag := "feat-blog-subtitle-feature-image"
  prs := [1047]

#doc (Manual) "Subtitle and Feature Image Metadata Fields in Blog" =>

Added optional subtitle and featured image fields in a blog post's metadata.
A featured image is a large image that's given prominent placement for a post.
The default theme shows the featured image both in the post list and in the post itself.
A featured image consists of the image's address and its alternative text.

:::paragraph
These fields are both optional, which means migration of old posts is optional.
The unset fields will simply not be displayed.
If you would like your old posts to be migrated to include a featured image and subtitle, then:

* Add a field `subtitle` to your post's metadata, for example: `subtitle := "an explanation using Lean"`.
* Add a field `featuredImage` with the image's address and a description of it to your post's metadata, for example: `featuredImage := some { src := "static/post-images/mypicture.png", alt := "A diagram of the proof" }`. An empty `alt` marks the image as decorative.
:::
